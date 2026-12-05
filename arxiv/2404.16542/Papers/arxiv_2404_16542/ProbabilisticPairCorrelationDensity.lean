module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Hauke, Agamemnon Zafeiropoulos, "On
   inhomogeneous Poissonian pair correlations", arXiv:2404.16542v1,
   https://arxiv.org/abs/2404.16542v1, DOI: https://doi.org/10.1017/s0305004125000301. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Equidistribution.InhomPairCorrelation.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2404_16542.ProbabilisticPairCorrelationMeasure

import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic
import TauCeti.Probability.Density

/-!
# Correlation Density, Expectation Convergence, and Conditional Slice Bounds

Defines the correlation density $d(t) = \int_0^1 g(x)\,g(\{x + t\})\,\mathrm{d}x$, proves
convergence $\mathbb{E}[R_2(X, \gamma, s, N)] \to 2s\,d(\gamma)$, and establishes the
conditional slice and three-variable expectation bounds used in the $O(N^{-1/2})$ variance
estimate.

## Main declarations

- `corrDensity`
- `corrDensity_def`
- `corrDensity_add_one`
- `corrDensity_neg`
- `abs_corrDensity_le`
- `continuous_corrDensity`
- `integral_periodic_sub_eq_corrDensity`
- `integral_distInt_le_eq`
- `pairCorrelationCount_eq_sum`
- `card_offDiag_Icc`
- `tendsto_integral_pairCorrelationCount`
- `pairInd`
- `pairInd_def`
- `pairInd_nonneg`
- `pairInd_le_one`
- `abs_pairInd_le_one`
- `pairInd_sq`
- `measurable_pairInd`
- `condSlice`
- `condSlice_def`
- `condSlice_nonneg`
- `condSlice_eq_densityMeasure`
- `condSlice_neg_eq`
- `measurable_condSlice`
- `condSlice_le_sqrt`
- `integral_densityMeasure_condSlice_sq_le`
- `integral_triple_indep`

## Source correspondence

- `main.tex`, Section 2.1 (`\label{d_function}`,
  `\label{second_moment}`).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2404_16542

private noncomputable abbrev μIoc : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)

/-! ### 3. Correlation function d(t) and expectation of R₂ -/

/-- Pairwise correlation density function
$d(t) = \int_0^1 g(x)\,g(\{x + t\})\,\mathrm{d}x$ for $t \in \mathbb{R}$. -/
noncomputable def corrDensity (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, g x * Real.periodicModOne g (x + t)

/-- Definitional equality for `corrDensity`. -/
theorem corrDensity_def (g : ℝ → ℝ) (t : ℝ) :
    corrDensity g t = ∫ x in (0 : ℝ)..1, g x * Real.periodicModOne g (x + t) :=
  rfl

private lemma corrDensity_eq_gClamp {g : ℝ → ℝ}
    (hgnn : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] g) (t : ℝ) :
    corrDensity g t = ∫ x in (0 : ℝ)..1, gClamp g x * Real.periodicModOne (gClamp g) (x + t) := by
  rw [corrDensity_def, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  have h1 : g =ᵐ[μIoc] gClamp g :=
    ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self (gClamp_ae_eq_on_Icc hgnn).symm
  have h2 : Real.periodicModOne g =ᵐ[volume] Real.periodicModOne (gClamp g) :=
    periodicModOne_ae_eq_of_ae_eq_on_Icc (gClamp_ae_eq_on_Icc hgnn).symm
  have h3 : (fun x : ℝ ↦ Real.periodicModOne g (x + t)) =ᵐ[μIoc]
      (fun x : ℝ ↦ Real.periodicModOne (gClamp g) (x + t)) :=
    ae_restrict_of_ae ((measurePreserving_add_right volume t).quasiMeasurePreserving.ae h2)
  refine integral_congr_ae ?_
  filter_upwards [h1, h3] with x hx1 hx2
  rw [hx1, hx2]

private lemma corrDensity_eq_periodic_gClamp {g : ℝ → ℝ}
    (hgnn : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] g) (t : ℝ) :
    corrDensity g t =
      ∫ x in (0 : ℝ)..1,
        Real.periodicModOne (gClamp g) x * Real.periodicModOne (gClamp g) (x + t) := by
  rw [corrDensity_eq_gClamp hgnn t, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  have h1 : gClamp g =ᵐ[μIoc] Real.periodicModOne (gClamp g) :=
    ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self
      (Real.periodicModOne_ae_eq_on_Icc (gClamp g)).symm
  exact integral_congr_ae (h1.mono fun x hx1 ↦ by dsimp only; rw [hx1])

/-- Periodicity `corrDensity g (t + 1) = corrDensity g t`. -/
theorem corrDensity_add_one (g : ℝ → ℝ) (t : ℝ) :
    corrDensity g (t + 1) = corrDensity g t := by
  rw [corrDensity_def, corrDensity_def]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [← add_assoc, Real.periodicModOne_add_one]

/-- Evenness `corrDensity g (-t) = corrDensity g t` of the correlation density function. -/
theorem corrDensity_neg (g : ℝ → ℝ)
    (hgnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)] g) (t : ℝ) :
    corrDensity g (-t) = corrDensity g t := by
  rw [corrDensity_eq_periodic_gClamp hgnn (-t), corrDensity_eq_periodic_gClamp hgnn t]
  let φ : ℝ → ℝ := fun u ↦ Real.periodicModOne (gClamp g) (u + t) * Real.periodicModOne (gClamp g) u
  have hφ_per : Function.Periodic φ 1 := fun u ↦ by
    change Real.periodicModOne (gClamp g) (u + 1 + t) * Real.periodicModOne (gClamp g) (u + 1) =
      Real.periodicModOne (gClamp g) (u + t) * Real.periodicModOne (gClamp g) u
    rw [add_right_comm, Real.periodicModOne_add_one, Real.periodicModOne_add_one]
  have h1 : (∫ x in (0 : ℝ)..1,
      Real.periodicModOne (gClamp g) x * Real.periodicModOne (gClamp g) (x + -t)) =
      ∫ x in (0 : ℝ)..1, φ (x - t) :=
    intervalIntegral.integral_congr fun x _ ↦ by
      dsimp only [φ]
      rw [sub_add_cancel, ← sub_eq_add_neg, mul_comm]
  have hcomp := intervalIntegral.integral_comp_sub_right (a := 0) (b := 1) φ t
  rw [h1, hcomp, zero_sub, show (1 - t : ℝ) = -t + 1 by ring,
    hφ_per.intervalIntegral_add_eq (-t) 0, zero_add]
  exact intervalIntegral.integral_congr fun u _ ↦ mul_comm _ _

/-- Cauchy--Schwarz upper bound $|d(t)| \le \int_0^1 g(x)^2\,\mathrm{d}x$. -/
theorem abs_corrDensity_le (g : ℝ → ℝ)
    (hgL2 : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hgnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)] g) (t : ℝ) :
    |corrDensity g t| ≤ ∫ x in (0 : ℝ)..1, g x ^ 2 := by
  rw [corrDensity_eq_gClamp hgnn t, intervalIntegral.integral_of_le zero_le_one]
  have hf1_meas : AEStronglyMeasurable (gClamp g) μIoc :=
    (aestronglyMeasurable_gClamp hgL2.aestronglyMeasurable).mono_measure Measure.restrict_le_self
  have hf2_meas : AEStronglyMeasurable (fun x : ℝ ↦ Real.periodicModOne (gClamp g) (x + t)) μIoc :=
    ((aestronglyMeasurable_periodicModOne_gClamp hgL2 hgnn).comp_quasiMeasurePreserving
      (measurePreserving_add_right volume t).quasiMeasurePreserving).mono_measure
      Measure.restrict_le_self
  have hf1_sq : Integrable (fun x : ℝ ↦ gClamp g x ^ 2) μIoc :=
    (integrable_gClamp_sq hgL2 hgnn).mono_measure Measure.restrict_le_self
  have hf2_sq : Integrable (fun x : ℝ ↦ Real.periodicModOne (gClamp g) (x + t) ^ 2) μIoc :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral_periodicModOne_gClamp_sq hgL2 hgnn t).1
  have hcs := integral_abs_mul_le_sqrt_mul_sqrt hf1_meas hf2_meas hf1_sq hf2_sq
  have hval1 : ∫ x, gClamp g x ^ 2 ∂μIoc = ∫ x in (0 : ℝ)..1, g x ^ 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self
      (gClamp_ae_eq_on_Icc hgnn)).mono fun x hx ↦ by dsimp only; rw [hx])
  have hval2 : ∫ x, Real.periodicModOne (gClamp g) (x + t) ^ 2 ∂μIoc =
      ∫ x in (0 : ℝ)..1, g x ^ 2 := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    exact (intervalIntegral_periodicModOne_gClamp_sq hgL2 hgnn t).2
  have hnorm : |∫ x, gClamp g x * Real.periodicModOne (gClamp g) (x + t) ∂μIoc| ≤
      ∫ x, |gClamp g x * Real.periodicModOne (gClamp g) (x + t)| ∂μIoc :=
    abs_integral_le_integral_abs
  rw [hval1, hval2] at hcs
  have hnn : 0 ≤ ∫ x in (0 : ℝ)..1, g x ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  exact hnorm.trans (hcs.trans_eq (Real.mul_self_sqrt hnn))

/-- Continuity of the correlation density function
$t \mapsto \int_0^1 g(x)\,g(\{x + t\})\,\mathrm{d}x$ on $\mathbb{R}$. -/
theorem continuous_corrDensity (g : ℝ → ℝ)
    (hgL2 : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hgnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)] g) :
    Continuous (corrDensity g) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let χ : ℝ → ℝ := Set.indicator (Set.Icc (-1 : ℝ) 2)
    (fun y ↦ Real.periodicModOne (gClamp g) (y + t₀))
  have hχ_meas : AEStronglyMeasurable χ volume :=
    ((aestronglyMeasurable_periodicModOne_gClamp hgL2 hgnn).comp_quasiMeasurePreserving
      (measurePreserving_add_right volume t₀).quasiMeasurePreserving).indicator measurableSet_Icc
  have hχ_memLp : MemLp χ 2 volume := by
    rw [memLp_two_iff_integrable_sq hχ_meas]
    have hshift_on : IntegrableOn
        (fun y : ℝ ↦ Real.periodicModOne (gClamp g) (y + t₀) ^ 2) (Set.Icc (-1 : ℝ) 2) volume := by
      have hpre := integrableOn_periodicModOne_gClamp_sq_Icc hgL2 hgnn
        (by linarith : -1 + t₀ ≤ 2 + t₀)
      have himg : (fun y : ℝ ↦ y + t₀) '' Set.Icc (-1 : ℝ) 2 = Set.Icc (-1 + t₀) (2 + t₀) := by
        ext z
        simp only [Set.mem_image, Set.mem_Icc]
        exact ⟨fun ⟨y, hy, hyz⟩ ↦ ⟨by linarith, by linarith⟩,
          fun hz ↦ ⟨z - t₀, ⟨by linarith, by linarith⟩, by ring⟩⟩
      rw [← himg] at hpre
      exact ((measurePreserving_add_right volume t₀).integrableOn_image
        (measurableEmbedding_addRight t₀)).mp hpre
    have heq_sq : (fun y : ℝ ↦ χ y ^ 2) =
        Set.indicator (Set.Icc (-1 : ℝ) 2)
          (fun y : ℝ ↦ Real.periodicModOne (gClamp g) (y + t₀) ^ 2) := by
      ext y
      simp only [χ, Set.indicator_apply]
      split_ifs <;> simp
    rw [heq_sq]
    exact hshift_on.integrable_indicator measurableSet_Icc
  have hg_memLp : MemLp (gClamp g) 2 volume :=
    (memLp_two_iff_integrable_sq (aestronglyMeasurable_gClamp hgL2.aestronglyMeasurable)).mpr
      (integrable_gClamp_sq hgL2 hgnn)
  let G : Lp ℝ 2 volume := hg_memLp.toLp (gClamp g)
  let F : Lp ℝ 2 volume := hχ_memLp.toLp χ
  let transMap : C(ℝ, C(ℝ, ℝ)) :=
    (ContinuousMap.mk (fun p : ℝ × ℝ ↦ p.2 + p.1) (continuous_snd.add continuous_fst)).curry
  let Φ : ℝ → Lp ℝ 2 volume := fun h ↦
    Lp.compMeasurePreserving (transMap h) (measurePreserving_add_right volume h) F
  have hΦ_cont : Continuous Φ :=
    continuous_const.compMeasurePreservingLp transMap.continuous
      (measurePreserving_add_right volume) (by norm_num)
  let ψ : ℝ → ℝ := fun h ↦ @inner ℝ (Lp ℝ 2 volume) _ G (Φ h)
  have hψ_cont : Continuous ψ := continuous_const.inner hΦ_cont
  have hev : (fun h : ℝ ↦ corrDensity g (t₀ + h)) =ᶠ[nhds 0] ψ := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) fun h hh ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    dsimp only
    rw [corrDensity_eq_gClamp hgnn (t₀ + h), intervalIntegral.integral_of_le zero_le_one]
    have hinner : ψ h = ∫ x : ℝ, (G : ℝ → ℝ) x * (Φ h : ℝ → ℝ) x ∂volume := by
      change @inner ℝ (Lp ℝ 2 volume) _ G (Φ h) = _
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [RCLike.inner_apply, conj_trivial, mul_comm]
    have hG_ae : (G : ℝ → ℝ) =ᵐ[volume] gClamp g := hg_memLp.coeFn_toLp
    have hΦ_ae : (Φ h : ℝ → ℝ) =ᵐ[volume] fun x : ℝ ↦ χ (x + h) :=
      (Lp.coeFn_compMeasurePreserving F (measurePreserving_add_right volume h)).trans
        (Filter.EventuallyEq.comp_tendsto hχ_memLp.coeFn_toLp
          (measurePreserving_add_right volume h).quasiMeasurePreserving.tendsto_ae)
    have hint_all : ∫ x : ℝ, (G : ℝ → ℝ) x * (Φ h : ℝ → ℝ) x ∂volume =
        ∫ x : ℝ, gClamp g x * χ (x + h) ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [hG_ae, hΦ_ae] with x hx1 hx2
      rw [hx1, hx2]
    have hint_icc : ∫ x : ℝ, gClamp g x * χ (x + h) ∂volume =
        ∫ x in Set.Icc (0 : ℝ) 1, gClamp g x * χ (x + h) := by
      rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      rw [Set.indicator_apply]
      split_ifs with hx
      · rfl
      · dsimp only; rw [gClamp_eq_zero_of_not_mem hx, zero_mul]
    have hint_ioc : ∫ x in Set.Icc (0 : ℝ) 1, gClamp g x * χ (x + h) =
        ∫ x in Set.Ioc (0 : ℝ) 1, gClamp g x * Real.periodicModOne (gClamp g) (x + (t₀ + h)) := by
      rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      have hmem : x + h ∈ Set.Icc (-1 : ℝ) 2 := by
        rcases abs_lt.mp hh with ⟨hh1, hh2⟩
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      simp only [χ, Set.indicator_apply, hmem, ↓reduceIte, add_assoc, add_comm h t₀]
    rw [hinner, hint_all, hint_icc, hint_ioc]
  have hcont0 : ContinuousAt (fun h : ℝ ↦ corrDensity g (t₀ + h)) 0 :=
    hψ_cont.continuousAt.congr hev.symm
  have hsub : ContinuousAt (fun t : ℝ ↦ t - t₀) t₀ := continuousAt_id.sub continuousAt_const
  have hcomp : ContinuousAt ((fun h : ℝ ↦ corrDensity g (t₀ + h)) ∘ fun t : ℝ ↦ t - t₀) t₀ :=
    hcont0.comp_of_eq hsub (sub_self t₀)
  simpa only [Function.comp_def, add_sub_cancel] using hcomp

private lemma integral_densityMeasure_eq {g : ℝ → ℝ}
    (hgL2 : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) (F : ℝ → ℝ) :
    ∫ x, F x ∂(densityMeasure g) = ∫ x, gClamp g x * F x ∂μIoc := by
  rw [densityMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
    (aestronglyMeasurable_gClamp hgL2.aestronglyMeasurable).aemeasurable
    (ae_of_all _ (gClamp_nonneg g))]
  simp_rw [smul_eq_mul]
  have hicc : ∫ x, gClamp g x * F x ∂volume = ∫ x in Set.Icc (0 : ℝ) 1, gClamp g x * F x := by
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    rw [Set.indicator_apply]
    split_ifs with hx
    · rfl
    · dsimp only; rw [gClamp_eq_zero_of_not_mem hx, zero_mul]
  rw [hicc, setIntegral_congr_set Ioc_ae_eq_Icc.symm]

/-- Expectation of a $1$-periodic bounded measurable function of $X_m - X_n$ ($m \neq n$) in terms
of the correlation density $d(t)$. -/
theorem integral_periodic_sub_eq_corrDensity
    {Ω : Type*} [MeasurableSpace Ω] (ℙ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure ℙ]
    (g : ℝ → ℝ)
    (hgL2 : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hgnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)] g)
    (hg1 : ∫ x in (0 : ℝ)..1, g x = 1)
    (X : ℕ → Ω → ℝ) (hXm : ∀ n : ℕ, Measurable (X n))
    (hXind : ProbabilityTheory.iIndepFun X ℙ)
    (hXunif : ∀ n : ℕ, 1 ≤ n → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ℙ.real {ω | X n ω < t} = ∫ x in (0 : ℝ)..t, g x)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ≠ n)
    (ψ : ℝ → ℝ) (hψ_meas : Measurable ψ) (hψ_per : Function.Periodic ψ 1)
    {C : ℝ} (hψ_bdd : ∀ x : ℝ, |ψ x| ≤ C) :
    ∫ ω, ψ (X m ω - X n ω) ∂ℙ = ∫ t in (0 : ℝ)..1, ψ t * corrDensity g t := by
  have hprob_ν : IsProbabilityMeasure (densityMeasure g) :=
    isProbabilityMeasure_densityMeasure g hgL2 hgnn hg1
  have hmap_m : Measure.map (X m) ℙ = densityMeasure g :=
    measure_map_eq_withDensity_of_cdf ℙ g hgL2 hgnn hg1 (X m) (hXm m) (hXunif m hm)
  have hmap_n : Measure.map (X n) ℙ = densityMeasure g :=
    measure_map_eq_withDensity_of_cdf ℙ g hgL2 hgnn hg1 (X n) (hXm n) (hXunif n hn)
  have hind : ProbabilityTheory.IndepFun (X m) (X n) ℙ := hXind.indepFun hmn
  have hmap_pair : Measure.map (fun ω ↦ (X m ω, X n ω)) ℙ =
      (densityMeasure g).prod (densityMeasure g) := by
    rw [hind.map_prod_eq_prod_map_map (hXm m).aemeasurable (hXm n).aemeasurable, hmap_m, hmap_n]
  let Φ : ℝ × ℝ → ℝ := fun u ↦ ψ (u.1 - u.2)
  have hΦ_meas : Measurable Φ := hψ_meas.comp (measurable_fst.sub measurable_snd)
  have hΦ_int : Integrable Φ ((densityMeasure g).prod (densityMeasure g)) :=
    integrable_of_abs_le hΦ_meas C (fun u ↦ hψ_bdd (u.1 - u.2))
  have hstep1 : ∫ ω, ψ (X m ω - X n ω) ∂ℙ =
      ∫ x, (∫ y, ψ (x - y) ∂(densityMeasure g)) ∂(densityMeasure g) := by
    change ∫ ω, Φ (X m ω, X n ω) ∂ℙ = _
    rw [← integral_map ((hXm m).prodMk (hXm n)).aemeasurable hΦ_meas.aestronglyMeasurable,
      hmap_pair, integral_prod Φ hΦ_int]
  have hinner : ∀ x : ℝ, ∫ y, ψ (x - y) ∂(densityMeasure g) =
      ∫ t, Real.periodicModOne (gClamp g) (x - t) * ψ t ∂μIoc := fun x ↦ by
    rw [integral_densityMeasure_eq hgL2 (fun y ↦ ψ (x - y))]
    have hae : (fun y ↦ gClamp g y * ψ (x - y)) =ᵐ[μIoc]
        (fun y ↦ Real.periodicModOne (gClamp g) y * ψ (x - y)) :=
      (ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self
        (Real.periodicModOne_ae_eq_on_Icc (gClamp g)).symm).mono fun y hy ↦ by
          dsimp only; rw [hy]
    rw [integral_congr_ae hae, ← intervalIntegral.integral_of_le zero_le_one]
    let φ : ℝ → ℝ := fun t ↦ Real.periodicModOne (gClamp g) (x - t) * ψ t
    have hφ_per : Function.Periodic φ 1 := fun t ↦ by
      simp only [φ, show x - (t + 1) = (x - t) - 1 by ring, Real.periodicModOne_sub_one, hψ_per t]
    have h1 : (∫ y in (0 : ℝ)..1, Real.periodicModOne (gClamp g) y * ψ (x - y)) =
        ∫ y in (0 : ℝ)..1, φ (x - y) :=
      intervalIntegral.integral_congr fun y _ ↦ by simp only [φ, sub_sub_cancel, mul_comm]
    have hcomp := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) φ x
    rw [h1, hcomp, sub_zero,
      show (∫ t in (x - 1)..x, φ t) = ∫ t in (x - 1)..((x - 1) + 1), φ t by ring_nf,
      hφ_per.intervalIntegral_add_eq (x - 1) 0, zero_add,
      intervalIntegral.integral_of_le zero_le_one]
  rw [hstep1, integral_densityMeasure_eq hgL2]
  simp_rw [hinner]
  let H : ℝ × ℝ → ℝ := fun p ↦ gClamp g p.1 * (Real.periodicModOne (gClamp g) (p.1 - p.2) * ψ p.2)
  have hg_ioc_meas : AEStronglyMeasurable (gClamp g) μIoc :=
    (aestronglyMeasurable_gClamp hgL2.aestronglyMeasurable).mono_measure Measure.restrict_le_self
  have hsub_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ Real.periodicModOne (gClamp g) (p.1 - p.2))
      (μIoc.prod μIoc) :=
    aestronglyMeasurable_comp_sub (aestronglyMeasurable_periodicModOne_gClamp hgL2 hgnn)
      μIoc μIoc Measure.restrict_le_self.absolutelyContinuous
  have hH_meas : AEStronglyMeasurable H (μIoc.prod μIoc) :=
    hg_ioc_meas.comp_fst.mul (hsub_meas.mul hψ_meas.aestronglyMeasurable.comp_snd)
  have hC_nn : 0 ≤ C := (abs_nonneg (ψ 0)).trans (hψ_bdd 0)
  have hsq1 : Integrable (fun p : ℝ × ℝ ↦ gClamp g p.1 ^ 2) (μIoc.prod μIoc) :=
    ((integrable_gClamp_sq hgL2 hgnn).mono_measure Measure.restrict_le_self).comp_fst μIoc
  have hsq2_meas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ Real.periodicModOne (gClamp g) (p.1 - p.2) ^ 2) (μIoc.prod μIoc) :=
    hsub_meas.pow 2
  have hsq2 : Integrable (fun p : ℝ × ℝ ↦ Real.periodicModOne (gClamp g) (p.1 - p.2) ^ 2)
      (μIoc.prod μIoc) := by
    refine ⟨hsq2_meas, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hsq2_meas.eNorm]
    have hrow : ∀ x : ℝ, ∫⁻ y : ℝ, ‖Real.periodicModOne (gClamp g) (x - y) ^ 2‖ₑ ∂μIoc =
        ENNReal.ofReal (∫ u in (0 : ℝ)..1, g u ^ 2) := fun x ↦ by
      let h : ℝ → ℝ := fun u ↦ Real.periodicModOne (gClamp g) u ^ 2
      have hh_per : Function.Periodic h 1 := fun u ↦ by
        simp only [h, Real.periodicModOne_add_one]
      have h01 : IntervalIntegrable h volume 0 1 := by
        simpa [h] using (intervalIntegral_periodicModOne_gClamp_sq hgL2 hgnn 0).1
      have hint_x : IntervalIntegrable
          (fun y : ℝ ↦ Real.periodicModOne (gClamp g) (x - y) ^ 2) volume 0 1 := by
        have hcomp_int :=
          ((hh_per.intervalIntegrable₀ one_ne_zero (by simpa using h01) (x - 1) x).comp_sub_left
            x).symm
        simpa [h] using hcomp_int
      have hint_ioc : Integrable
          (fun y : ℝ ↦ Real.periodicModOne (gClamp g) (x - y) ^ 2) μIoc :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint_x
      simp_rw [Real.eNorm_of_nonneg (sq_nonneg _)]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_ioc (ae_of_all _ fun _ ↦ sq_nonneg _),
        ← intervalIntegral.integral_of_le zero_le_one]
      congr 1
      have hcomp := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) h x
      rw [sub_zero] at hcomp
      change (∫ y in (0 : ℝ)..1, h (x - y)) = ∫ u in (0 : ℝ)..1, g u ^ 2
      rw [hcomp]
      have hper_eq := hh_per.intervalIntegral_add_eq (x - 1) 0
      rw [zero_add, show (x - 1) + 1 = x by ring] at hper_eq
      rw [hper_eq]
      simpa [h] using (intervalIntegral_periodicModOne_gClamp_sq hgL2 hgnn 0).2
    simp_rw [hrow, lintegral_const]
    have hμ_one : μIoc Set.univ = 1 := by
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc, sub_zero,
        ENNReal.ofReal_one]
    rw [hμ_one, mul_one]
    exact ENNReal.ofReal_lt_top
  have hH_int : Integrable H (μIoc.prod μIoc) := by
    refine Integrable.mono' (((hsq1.add hsq2).const_mul (1 / 2)).const_mul C) hH_meas
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    have h1 : |H p| ≤ C * (|gClamp g p.1| * |Real.periodicModOne (gClamp g) (p.1 - p.2)|) := by
      simp only [H, abs_mul]
      calc |gClamp g p.1| * (|Real.periodicModOne (gClamp g) (p.1 - p.2)| * |ψ p.2|)
          ≤ |gClamp g p.1| * (|Real.periodicModOne (gClamp g) (p.1 - p.2)| * C) := by
              gcongr; exact hψ_bdd p.2
        _ = C * (|gClamp g p.1| * |Real.periodicModOne (gClamp g) (p.1 - p.2)|) := by ring
    have h2 : |gClamp g p.1| * |Real.periodicModOne (gClamp g) (p.1 - p.2)| ≤
        (1 / 2) * (gClamp g p.1 ^ 2 + Real.periodicModOne (gClamp g) (p.1 - p.2) ^ 2) := by
      nlinarith [sq_nonneg (|gClamp g p.1| - |Real.periodicModOne (gClamp g) (p.1 - p.2)|),
        sq_abs (gClamp g p.1), sq_abs (Real.periodicModOne (gClamp g) (p.1 - p.2))]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hC_nn)
  have hswap : (∫ x : ℝ, gClamp g x * ∫ t : ℝ, Real.periodicModOne (gClamp g) (x - t) * ψ t ∂μIoc
      ∂μIoc) = ∫ t : ℝ, ∫ x : ℝ, H (x, t) ∂μIoc ∂μIoc := by
    simp_rw [← integral_const_mul]
    exact integral_integral_swap hH_int
  rw [hswap, intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  have hcomm : (fun x : ℝ ↦ H (x, t)) =
      fun x : ℝ ↦ ψ t * (gClamp g x * Real.periodicModOne (gClamp g) (x + (-t))) := by
    ext x
    simp only [H, sub_eq_add_neg]
    ring
  dsimp only
  rw [hcomm, integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
    ← corrDensity_eq_gClamp hgnn (-t), corrDensity_neg g hgnn t]

private lemma distInt_eq_abs_of_abs_le_half {u : ℝ} (hu : |u| ≤ 1 / 2) :
    Real.distInt u = |u| := by
  refine le_antisymm (by simpa using Real.distInt_le_abs_sub_int u 0) ?_
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq u
  rw [hm]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hm_abs : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    have htri : |(m : ℝ)| ≤ |u - (m : ℝ)| + |u| := by
      calc |(m : ℝ)| = |-(u - (m : ℝ)) + u| := by ring_nf
        _ ≤ |-(u - (m : ℝ))| + |u| := abs_add_le _ _
        _ = |u - (m : ℝ)| + |u| := by rw [abs_neg]
    rcases abs_le.mp hu with ⟨hu1, hu2⟩
    linarith

/-- Unit-interval integral of $\mathbf{1}_{\|t - \gamma\| \le r}$ equals $2r$ for
$0 \le r < 1/2$. -/
theorem integral_distInt_le_eq {γ r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1 / 2) :
    ∫ t in (0 : ℝ)..1, (if Real.distInt (t - γ) ≤ r then (1 : ℝ) else 0) = 2 * r := by
  let ψ : ℝ → ℝ := fun t ↦ if Real.distInt (t - γ) ≤ r then 1 else 0
  have hψ_per : Function.Periodic ψ 1 := fun t ↦ by
    simp only [ψ, show t + 1 - γ = (t - γ) + 1 by ring, Real.distInt_add_one]
  change ∫ t in (0 : ℝ)..1, ψ t = 2 * r
  rw [show (∫ t in (0 : ℝ)..1, ψ t) = ∫ t in (γ - 1 / 2)..(γ - 1 / 2 + 1), ψ t from by
    simpa using (hψ_per.intervalIntegral_add_eq (γ - 1 / 2) 0).symm]
  have h1 : (∫ t in (γ - 1 / 2)..(γ - 1 / 2 + 1), ψ t) =
      ∫ t in (γ - 1 / 2)..(γ - 1 / 2 + 1), if Real.distInt (t - γ) ≤ r then (1 : ℝ) else 0 := rfl
  have hcomp := intervalIntegral.integral_comp_sub_right
    (a := γ - 1 / 2) (b := γ - 1 / 2 + 1)
    (fun u : ℝ ↦ if Real.distInt u ≤ r then (1 : ℝ) else 0) γ
  rw [h1, hcomp, show γ - 1 / 2 + 1 - γ = (1 / 2 : ℝ) by ring,
    show γ - 1 / 2 - γ = (-1 / 2 : ℝ) by ring,
    intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
  have hcongr : Set.EqOn (fun u : ℝ ↦ if Real.distInt u ≤ r then (1 : ℝ) else 0)
      (Set.indicator (Set.Icc (-r) r) (fun _ ↦ (1 : ℝ))) (Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)) := by
    intro u hu
    have habs : |u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    dsimp only
    simp only [distInt_eq_abs_of_abs_le_half habs, Set.indicator_apply, Set.mem_Icc, abs_le]
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_indicator measurableSet_Icc,
    setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  have hinter : Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ) ∩ Set.Icc (-r) r = Set.Icc (-r) r :=
    Set.inter_eq_right.mpr fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [hinter, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
  ring

private lemma integral_distInt_le_mul_corrDensity {g : ℝ → ℝ}
    {γ r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1 / 2) :
    ∫ t in (0 : ℝ)..1,
      (if Real.distInt (t - γ) ≤ r then (1 : ℝ) else 0) * corrDensity g t =
      ∫ t in (γ - r)..(γ + r), corrDensity g t := by
  let ψ : ℝ → ℝ := fun t ↦ (if Real.distInt (t - γ) ≤ r then 1 else 0) * corrDensity g t
  have hψ_per : Function.Periodic ψ 1 := fun t ↦ by
    simp only [ψ, show t + 1 - γ = (t - γ) + 1 by ring, Real.distInt_add_one, corrDensity_add_one]
  change ∫ t in (0 : ℝ)..1, ψ t = ∫ t in (γ - r)..(γ + r), corrDensity g t
  rw [show (∫ t in (0 : ℝ)..1, ψ t) = ∫ t in (γ - 1 / 2)..(γ - 1 / 2 + 1), ψ t from by
    simpa using (hψ_per.intervalIntegral_add_eq (γ - 1 / 2) 0).symm]
  have h1 : (∫ t in (γ - 1 / 2)..(γ - 1 / 2 + 1), ψ t) =
      ∫ t in (γ - 1 / 2)..(γ - 1 / 2 + 1),
        (if Real.distInt (t - γ) ≤ r then (1 : ℝ) else 0) * corrDensity g ((t - γ) + γ) :=
    intervalIntegral.integral_congr fun t _ ↦ by simp only [ψ, sub_add_cancel]
  have hcomp := intervalIntegral.integral_comp_sub_right
    (a := γ - 1 / 2) (b := γ - 1 / 2 + 1)
    (fun u : ℝ ↦ (if Real.distInt u ≤ r then (1 : ℝ) else 0) * corrDensity g (u + γ)) γ
  rw [h1, hcomp, show γ - 1 / 2 + 1 - γ = (1 / 2 : ℝ) by ring,
    show γ - 1 / 2 - γ = (-1 / 2 : ℝ) by ring,
    intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
  have hne : ∀ᵐ u : ℝ ∂volume, u ≠ -r := by
    rw [ae_iff]
    simp [MeasureTheory.measure_singleton]
  have hcongr : ∀ᵐ u ∂volume, u ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2) →
      (if Real.distInt u ≤ r then (1 : ℝ) else 0) * corrDensity g (u + γ) =
      Set.indicator (Set.Ioc (-r) r) (fun u : ℝ ↦ corrDensity g (u + γ)) u := by
    filter_upwards [hne] with u h1 hu
    have habs : |u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    simp only [distInt_eq_abs_of_abs_le_half habs, Set.indicator_apply]
    have hiff : |u| ≤ r ↔ u ∈ Set.Ioc (-r) r := by
      rw [abs_le, Set.mem_Ioc]
      exact ⟨fun ⟨h2, h3⟩ ↦ ⟨lt_of_le_of_ne h2 (Ne.symm h1), h3⟩, fun ⟨h2, h3⟩ ↦ ⟨h2.le, h3⟩⟩
    by_cases ha : |u| ≤ r
    · have hb : u ∈ Set.Ioc (-r) r := hiff.mp ha
      simp only [ha, hb, ↓reduceIte, one_mul]
    · have hb : u ∉ Set.Ioc (-r) r := mt hiff.mpr ha
      simp only [ha, hb, ↓reduceIte, zero_mul]
  rw [setIntegral_congr_ae measurableSet_Ioc hcongr, setIntegral_indicator measurableSet_Ioc]
  have hinter : Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ) ∩ Set.Ioc (-r) r = Set.Ioc (-r) r :=
    Set.inter_eq_right.mpr fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [hinter, ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
  have hshift := intervalIntegral.integral_comp_add_right (corrDensity g) γ (a := -r) (b := r)
  rw [hshift, show -r + γ = γ - r by ring, add_comm r γ]

/-- Expansion of `Real.inhomPairCorrelationCount` as a sum over off-diagonal index pairs. -/
theorem pairCorrelationCount_eq_sum (x : ℕ → ℝ) (γ s : ℝ) (N : ℕ) :
    Real.inhomPairCorrelationCount x γ s N =
      (1 / (N : ℝ)) * ∑ p ∈ (Finset.Icc 1 N).offDiag,
        if Real.distInt (x p.1 - x p.2 - γ) ≤ s / (N : ℝ) then (1 : ℝ) else 0 := by
  rw [Real.inhomPairCorrelationCount_def]
  have hfilter :
      ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p : ℕ × ℕ ↦
        p.1 ≠ p.2 ∧ Real.distInt (x p.1 - x p.2 - γ) ≤ s / (N : ℝ)) =
      ((Finset.Icc 1 N).offDiag.filter fun p : ℕ × ℕ ↦
        Real.distInt (x p.1 - x p.2 - γ) ≤ s / (N : ℝ)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
    tauto
  rw [hfilter, Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  ring

/-- Cardinality of `(Finset.Icc 1 N).offDiag` cast to $\mathbb{R}$. -/
theorem card_offDiag_Icc (N : ℕ) :
    ((Finset.Icc 1 N).offDiag.card : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
  rw [Finset.offDiag_card, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_sub (Nat.le_mul_self N),
    Nat.cast_mul]
  ring

/-- Convergence of the expectation $\mathbb{E}[R_2(X, \gamma, s, N)]$ to
$2s \int_0^1 g(x)\,g(\{x + \gamma\})\,\mathrm{d}x$ as $N \to \infty$ for every $s > 0$. -/
theorem tendsto_integral_pairCorrelationCount
    {Ω : Type*} [MeasurableSpace Ω] (ℙ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure ℙ]
    (γ : ℝ) (g : ℝ → ℝ)
    (hgL2 : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hgnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)] g)
    (hg1 : ∫ x in (0 : ℝ)..1, g x = 1)
    (X : ℕ → Ω → ℝ) (hXm : ∀ n : ℕ, Measurable (X n))
    (hXind : ProbabilityTheory.iIndepFun X ℙ)
    (hXunif : ∀ n : ℕ, 1 ≤ n → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ℙ.real {ω | X n ω < t} = ∫ x in (0 : ℝ)..t, g x)
    {s : ℝ} (hs : 0 < s) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∫ ω, Real.inhomPairCorrelationCount (fun n ↦ X n ω) γ s N ∂ℙ)
      Filter.atTop
      (nhds (2 * s * corrDensity g γ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcont : ContinuousAt (corrDensity g) γ := (continuous_corrDensity g hgL2 hgnn).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (ε / (4 * s)) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (2 * s) (max (s / δ) (4 * s * |corrDensity g γ| / ε)))
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right N₀ 1) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_gt : max (2 * s) (max (s / δ) (4 * s * |corrDensity g γ| / ε)) < (N : ℝ) :=
    lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left N₀ 1) hN)
  have hN_2s : 2 * s < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN_gt
  have hN_δ : s / δ < (N : ℝ) :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hN_gt
  have hN_eps : 4 * s * |corrDensity g γ| / ε < (N : ℝ) :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hN_gt
  let r : ℝ := s / (N : ℝ)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 / 2 := by dsimp [r]; rw [div_lt_iff₀ hN_pos]; linarith
  have hrδ : r < δ := by dsimp [r]; rw [div_lt_comm₀ hN_pos hδ_pos]; exact hN_δ
  let ψ : ℝ → ℝ := fun u ↦ if Real.distInt (u - γ) ≤ r then 1 else 0
  have hψ_meas : Measurable ψ :=
    Measurable.ite (measurableSet_Iic.preimage
      (Real.continuous_distInt.measurable.comp (measurable_id.sub measurable_const)))
      measurable_const measurable_const
  have hψ_per : Function.Periodic ψ 1 := fun u ↦ by
    simp only [ψ, show u + 1 - γ = (u - γ) + 1 by ring, Real.distInt_add_one]
  have hψ_bdd : ∀ u : ℝ, |ψ u| ≤ 1 := fun u ↦ by simp only [ψ]; split_ifs <;> norm_num
  have hint_term : ∀ p ∈ (Finset.Icc 1 N).offDiag,
      Integrable (fun ω : Ω ↦ ψ (X p.1 ω - X p.2 ω)) ℙ := fun p _ ↦
    integrable_of_abs_le (hψ_meas.comp ((hXm p.1).sub (hXm p.2))) 1 (fun ω ↦ hψ_bdd _)
  have hexp_eq : ∫ ω, Real.inhomPairCorrelationCount (fun n ↦ X n ω) γ s N ∂ℙ =
      ((N : ℝ) - 1) * ∫ t in (γ - r)..(γ + r), corrDensity g t := by
    simp_rw [pairCorrelationCount_eq_sum]
    rw [integral_const_mul, integral_finsetSum _ hint_term]
    have hsum : ∑ p ∈ (Finset.Icc 1 N).offDiag, ∫ ω, ψ (X p.1 ω - X p.2 ω) ∂ℙ =
        ((Finset.Icc 1 N).offDiag.card : ℝ) * ∫ t in (γ - r)..(γ + r), corrDensity g t := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_offDiag, Finset.mem_Icc, Finset.mem_Icc] at hp
      rw [integral_periodic_sub_eq_corrDensity ℙ g hgL2 hgnn hg1 X hXm hXind hXunif
        hp.1.1 hp.2.1.1 hp.2.2 ψ hψ_meas hψ_per hψ_bdd,
        integral_distInt_le_mul_corrDensity hr0 hr1]
    rw [hsum, card_offDiag_Icc]
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    field_simp
  rw [Real.dist_eq, hexp_eq]
  have hconst_int : ∫ _t in (γ - r)..(γ + r), corrDensity g γ = 2 * r * corrDensity g γ := by
    rw [intervalIntegral.integral_const, smul_eq_mul, show γ + r - (γ - r) = 2 * r by ring]
  have hdiff_eq :
      ((N : ℝ) - 1) * (∫ t in (γ - r)..(γ + r), corrDensity g t) - 2 * s * corrDensity g γ =
      ((N : ℝ) - 1) * (∫ t in (γ - r)..(γ + r), (corrDensity g t - corrDensity g γ)) -
        2 * r * corrDensity g γ := by
    have hint1 : IntervalIntegrable (corrDensity g) volume (γ - r) (γ + r) :=
      (continuous_corrDensity g hgL2 hgnn).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun _ : ℝ ↦ corrDensity g γ) volume (γ - r) (γ + r) :=
      intervalIntegrable_const
    rw [intervalIntegral.integral_sub hint1 hint2, hconst_int]
    have hNr : (N : ℝ) * r = s := by dsimp [r]; field_simp [hN_pos.ne']
    calc ((N : ℝ) - 1) * (∫ t in (γ - r)..(γ + r), corrDensity g t) - 2 * s * corrDensity g γ
        = ((N : ℝ) - 1) * (∫ t in (γ - r)..(γ + r), corrDensity g t) -
            2 * ((N : ℝ) * r) * corrDensity g γ := by rw [hNr]
      _ = ((N : ℝ) - 1) * ((∫ t in (γ - r)..(γ + r), corrDensity g t) - 2 * r * corrDensity g γ) -
            2 * r * corrDensity g γ := by ring
  have hint_diff : |∫ t in (γ - r)..(γ + r), (corrDensity g t - corrDensity g γ)| ≤
      2 * r * (ε / (4 * s)) := by
    have hle : ∀ t ∈ Set.uIoc (γ - r) (γ + r),
        ‖corrDensity g t - corrDensity g γ‖ ≤ ε / (4 * s) := fun t ht ↦ by
      rw [Set.uIoc_of_le (by linarith)] at ht
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      refine (hδ ?_).le
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hle
    rw [Real.norm_eq_abs, show |(γ + r) - (γ - r)| = 2 * r by
      rw [abs_of_nonneg (by linarith)]; ring] at hint_norm
    linarith
  have hterm1 : |((N : ℝ) - 1) * (∫ t in (γ - r)..(γ + r), (corrDensity g t - corrDensity g γ))| <
      ε / 2 := by
    have hN1_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    rw [abs_mul, abs_of_nonneg (by linarith only [hN1_real] : 0 ≤ (N : ℝ) - 1)]
    have h1 : ((N : ℝ) - 1) * |∫ t in (γ - r)..(γ + r), (corrDensity g t - corrDensity g γ)| ≤
        ((N : ℝ) - 1) * (2 * r * (ε / (4 * s))) :=
      mul_le_mul_of_nonneg_left hint_diff (by linarith only [hN1_real])
    have h2 : ((N : ℝ) - 1) * (2 * r * (ε / (4 * s))) < (N : ℝ) * (2 * r * (ε / (4 * s))) :=
      mul_lt_mul_of_pos_right (by linarith) (by positivity)
    have h3 : (N : ℝ) * (2 * r * (ε / (4 * s))) = ε / 2 := by
      dsimp [r]; field_simp [hN_pos.ne', hs.ne']; ring
    linarith
  have hterm2 : |2 * r * corrDensity g γ| < ε / 2 := by
    rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg hr0]
    dsimp [r]
    rw [show 2 * (s / (N : ℝ)) * |corrDensity g γ| = (2 * s * |corrDensity g γ|) / (N : ℝ) by ring,
      div_lt_iff₀ hN_pos]
    have hlt : 4 * s * |corrDensity g γ| < ε * (N : ℝ) := by linarith [(div_lt_iff₀ hε).mp hN_eps]
    linarith
  rw [hdiff_eq]
  exact (abs_sub _ _).trans_lt (by linarith)

/-! ### 4. Second-moment and O(N⁻¹/²) variance bound -/

/-- Indicator of the pair-correlation window $\|x - y - \gamma\| \le r$. -/
noncomputable def pairInd (γ r x y : ℝ) : ℝ :=
  if Real.distInt (x - y - γ) ≤ r then 1 else 0

/-- Definitional equality for `pairInd`. -/
theorem pairInd_def (γ r x y : ℝ) :
    pairInd γ r x y = if Real.distInt (x - y - γ) ≤ r then 1 else 0 := rfl

/-- Nonnegativity of `pairInd`. -/
theorem pairInd_nonneg (γ r x y : ℝ) : 0 ≤ pairInd γ r x y := by
  rw [pairInd]; split_ifs <;> norm_num

/-- Upper bound `pairInd γ r x y ≤ 1`. -/
theorem pairInd_le_one (γ r x y : ℝ) : pairInd γ r x y ≤ 1 := by
  rw [pairInd]; split_ifs <;> norm_num

/-- Absolute bound `|pairInd γ r x y| ≤ 1`. -/
theorem abs_pairInd_le_one (γ r x y : ℝ) : |pairInd γ r x y| ≤ 1 :=
  abs_le.mpr ⟨by linarith [pairInd_nonneg γ r x y], pairInd_le_one γ r x y⟩

/-- Idempotence `pairInd γ r x y ^ 2 = pairInd γ r x y`. -/
theorem pairInd_sq (γ r x y : ℝ) : pairInd γ r x y ^ 2 = pairInd γ r x y := by
  rw [pairInd]; split_ifs <;> norm_num

private lemma pairInd_mul_self (γ r x y : ℝ) :
    pairInd γ r x y * pairInd γ r x y = pairInd γ r x y := by
  rw [pairInd]; split_ifs <;> norm_num

/-- Joint measurability of `pairInd γ r`. -/
theorem measurable_pairInd (γ r : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ pairInd γ r p.1 p.2) :=
  Measurable.ite (measurableSet_Iic.preimage (Real.continuous_distInt.measurable.comp
    ((measurable_fst.sub measurable_snd).sub measurable_const)))
    measurable_const measurable_const

private lemma intervalIntegral_pairInd_right {γ r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1 / 2) (x : ℝ) :
    ∫ y in (0 : ℝ)..1, pairInd γ r x y = 2 * r := by
  have hsymm : ∀ y : ℝ, pairInd γ r x y = if Real.distInt (y - (x - γ)) ≤ r then 1 else 0 :=
    fun y ↦ by simp only [pairInd, show x - y - γ = -(y - (x - γ)) by ring, Real.distInt_neg]
  simp_rw [hsymm]
  exact integral_distInt_le_eq hr0 hr1

private lemma intervalIntegral_pairInd_left {γ r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1 / 2) (y : ℝ) :
    ∫ x in (0 : ℝ)..1, pairInd γ r x y = 2 * r := by
  have hsymm : ∀ x : ℝ, pairInd γ r x y = if Real.distInt (x - (y + γ)) ≤ r then 1 else 0 :=
    fun x ↦ by simp only [pairInd, show x - y - γ = x - (y + γ) by ring]
  simp_rw [hsymm]
  exact integral_distInt_le_eq hr0 hr1

/-- Conditional pair-correlation slice $\int_0^1 \mathbf{1}_{\|x - y - \gamma\| \le r} g(y)\,dy$. -/
noncomputable def condSlice (g : ℝ → ℝ) (γ r x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, pairInd γ r x y * gClamp g y

/-- Definitional equality for `condSlice`. -/
theorem condSlice_def (g : ℝ → ℝ) (γ r x : ℝ) :
    condSlice g γ r x = ∫ y in (0 : ℝ)..1, pairInd γ r x y * gClamp g y := rfl

/-- Nonnegativity of `condSlice`. -/
theorem condSlice_nonneg (g : ℝ → ℝ) (γ r x : ℝ) : 0 ≤ condSlice g γ r x := by
  rw [condSlice, intervalIntegral.integral_of_le zero_le_one]
  exact integral_nonneg fun y ↦ mul_nonneg (pairInd_nonneg γ r x y) (gClamp_nonneg g y)

/-- Representation of `condSlice` as an integral against `densityMeasure g`. -/
theorem condSlice_eq_densityMeasure {g : ℝ → ℝ}
    (hgL2 : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) (γ r x : ℝ) :
    condSlice g γ r x = ∫ y, pairInd γ r x y ∂(densityMeasure g) := by
  rw [condSlice, intervalIntegral.integral_of_le zero_le_one,
    integral_densityMeasure_eq hgL2 (fun y ↦ pairInd γ r x y)]
  exact integral_congr_ae (ae_of_all _ fun y ↦ mul_comm _ _)

/-- Symmetry of the transposed slice integral under $\gamma \mapsto -\gamma$. -/
theorem condSlice_neg_eq {g : ℝ → ℝ}
    (hgL2 : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) (γ r x : ℝ) :
    (∫ y, pairInd γ r y x ∂(densityMeasure g)) = condSlice g (-γ) r x := by
  rw [condSlice_eq_densityMeasure hgL2 (-γ) r x]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [pairInd, show y - x - γ = -(x - y - (-γ)) by ring, Real.distInt_neg]

/-- Measurability of `condSlice g γ r`. -/
theorem measurable_condSlice {g : ℝ → ℝ}
    (hgL2 : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hgnn : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] g) (γ r : ℝ) :
    Measurable (condSlice g γ r) := by
  let g' : ℝ → ℝ := hgL2.aestronglyMeasurable.mk g
  have hg'_eq : ∀ x : ℝ, condSlice g γ r x = ∫ y, pairInd γ r x y * g' y ∂μIoc := fun x ↦ by
    rw [condSlice, intervalIntegral.integral_of_le zero_le_one]
    exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self
      ((gClamp_ae_eq_on_Icc hgnn).trans hgL2.aestronglyMeasurable.ae_eq_mk)).mono
      fun y hy ↦ by dsimp only; rw [hy])
  have hF_meas : Measurable (Function.uncurry fun x y : ℝ ↦ pairInd γ r x y * g' y) :=
    (measurable_pairInd γ r).mul
      (hgL2.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp measurable_snd)
  rw [show condSlice g γ r = fun x : ℝ ↦ ∫ y, pairInd γ r x y * g' y ∂μIoc from funext hg'_eq]
  exact hF_meas.stronglyMeasurable.integral_prod_right.measurable

/-- Pointwise bound `condSlice g γ r x ≤ √(2 * r * ∫ u in 0..1, g u ^ 2)`. -/
theorem condSlice_le_sqrt {g : ℝ → ℝ}
    (hgL2 : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hgnn : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] g)
    {γ r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1 / 2) (x : ℝ) :
    condSlice g γ r x ≤ Real.sqrt (2 * r * ∫ u in (0 : ℝ)..1, g u ^ 2) := by
  rw [condSlice, intervalIntegral.integral_of_le zero_le_one]
  have hf1_meas : AEStronglyMeasurable (fun y : ℝ ↦ pairInd γ r x y) μIoc :=
    ((measurable_pairInd γ r).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hf2_meas : AEStronglyMeasurable (gClamp g) μIoc :=
    (aestronglyMeasurable_gClamp hgL2.aestronglyMeasurable).mono_measure Measure.restrict_le_self
  have hf1_sq : Integrable (fun y : ℝ ↦ pairInd γ r x y ^ 2) μIoc :=
    integrable_of_abs_le ((measurable_pairInd γ r).comp (measurable_const.prodMk measurable_id)
      |>.pow_const 2) 1 (fun y ↦ by
        rw [abs_sq]; nlinarith [pairInd_nonneg γ r x y, pairInd_le_one γ r x y])
  have hf2_sq : Integrable (fun y : ℝ ↦ gClamp g y ^ 2) μIoc :=
    (integrable_gClamp_sq hgL2 hgnn).mono_measure Measure.restrict_le_self
  have hcs := integral_abs_mul_le_sqrt_mul_sqrt hf1_meas hf2_meas hf1_sq hf2_sq
  have hval1 : ∫ y, pairInd γ r x y ^ 2 ∂μIoc = 2 * r := by
    simp_rw [pairInd_sq]
    rw [← intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral_pairInd_right hr0 hr1 x
  have hval2 : ∫ y, gClamp g y ^ 2 ∂μIoc = ∫ u in (0 : ℝ)..1, g u ^ 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self
      (gClamp_ae_eq_on_Icc hgnn)).mono fun y hy ↦ by dsimp only; rw [hy])
  have hle : ∫ y, pairInd γ r x y * gClamp g y ∂μIoc ≤
      ∫ y, |pairInd γ r x y * gClamp g y| ∂μIoc :=
    integral_mono (integrable_mul_of_sq hf1_meas hf2_meas hf1_sq hf2_sq)
      (integrable_mul_of_sq hf1_meas hf2_meas hf1_sq hf2_sq).abs (fun _ ↦ le_abs_self _)
  rw [hval1, hval2, ← Real.sqrt_mul (by positivity)] at hcs
  exact hle.trans hcs

private lemma integral_condSlice_sq_le {g : ℝ → ℝ}
    (hgL2 : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hgnn : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] g)
    {γ r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1 / 2) :
    ∫ x in (0 : ℝ)..1, condSlice g γ r x ^ 2 ≤
      (2 * r) ^ 2 * ∫ u in (0 : ℝ)..1, g u ^ 2 := by
  set M₂ : ℝ := ∫ u in (0 : ℝ)..1, g u ^ 2
  have hg_sq_ioc : Integrable (fun u : ℝ ↦ gClamp g u ^ 2) μIoc :=
    (integrable_gClamp_sq hgL2 hgnn).mono_measure Measure.restrict_le_self
  have hg_ioc_meas : AEStronglyMeasurable (gClamp g) μIoc :=
    (aestronglyMeasurable_gClamp hgL2.aestronglyMeasurable).mono_measure Measure.restrict_le_self
  have hM₂_eq : ∫ u, gClamp g u ^ 2 ∂μIoc = M₂ := by
    dsimp only [M₂]
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self
      (gClamp_ae_eq_on_Icc hgnn)).mono fun u hu ↦ by dsimp only; rw [hu])
  let sliceSq : ℝ → ℝ := fun x ↦ ∫ y : ℝ, pairInd γ r x y * gClamp g y ^ 2 ∂μIoc
  have hsliceSq_nn : ∀ x : ℝ, 0 ≤ sliceSq x := fun x ↦
    integral_nonneg fun y ↦ mul_nonneg (pairInd_nonneg γ r x y) (sq_nonneg _)
  have hpt_sq : ∀ x : ℝ, condSlice g γ r x ^ 2 ≤ (2 * r) * sliceSq x := fun x ↦ by
    have hf1_m : AEStronglyMeasurable (fun y : ℝ ↦ pairInd γ r x y) μIoc :=
      ((measurable_pairInd γ r).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hf2_m : AEStronglyMeasurable (fun y : ℝ ↦ pairInd γ r x y * gClamp g y) μIoc :=
      hf1_m.mul hg_ioc_meas
    have hf1_s : Integrable (fun y : ℝ ↦ pairInd γ r x y ^ 2) μIoc :=
      integrable_of_abs_le ((measurable_pairInd γ r).comp (measurable_const.prodMk measurable_id)
        |>.pow_const 2) 1 (fun y ↦ by
          rw [abs_sq]; nlinarith [pairInd_nonneg γ r x y, pairInd_le_one γ r x y])
    have hf2_s : Integrable (fun y : ℝ ↦ (pairInd γ r x y * gClamp g y) ^ 2) μIoc := by
      have heq : (fun y : ℝ ↦ (pairInd γ r x y * gClamp g y) ^ 2) =
          fun y : ℝ ↦ pairInd γ r x y * gClamp g y ^ 2 := funext fun y ↦ by
        rw [mul_pow, pairInd_sq]
      rw [heq]
      refine Integrable.mono' hg_sq_ioc (hf1_m.mul (hg_ioc_meas.pow 2)) (ae_of_all _ fun y ↦ ?_)
      simp_rw [Real.norm_eq_abs]
      rw [abs_mul, abs_of_nonneg (pairInd_nonneg _ _ _ _), abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_left (sq_nonneg _) (pairInd_le_one γ r x y)
    have hcs := integral_abs_mul_le_sqrt_mul_sqrt hf1_m hf2_m hf1_s hf2_s
    have hprod_eq : (∫ y : ℝ, pairInd γ r x y * (pairInd γ r x y * gClamp g y) ∂μIoc) =
        condSlice g γ r x := by
      rw [condSlice, intervalIntegral.integral_of_le zero_le_one]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [← mul_assoc, pairInd_mul_self]
    have hval1 : (∫ y : ℝ, pairInd γ r x y ^ 2 ∂μIoc) = 2 * r := by
      simp_rw [pairInd_sq]
      rw [← intervalIntegral.integral_of_le zero_le_one]
      exact intervalIntegral_pairInd_right hr0 hr1 x
    have hval2 : (∫ y : ℝ, (pairInd γ r x y * gClamp g y) ^ 2 ∂μIoc) = sliceSq x := by
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [mul_pow, pairInd_sq]
    have hle_abs : condSlice g γ r x ≤
        Real.sqrt (2 * r) * Real.sqrt (sliceSq x) := by
      calc condSlice g γ r x
          = ∫ y : ℝ, pairInd γ r x y * (pairInd γ r x y * gClamp g y) ∂μIoc := hprod_eq.symm
        _ ≤ ∫ y : ℝ, |pairInd γ r x y * (pairInd γ r x y * gClamp g y)| ∂μIoc :=
            integral_mono (integrable_mul_of_sq hf1_m hf2_m hf1_s hf2_s)
              (integrable_mul_of_sq hf1_m hf2_m hf1_s hf2_s).abs (fun _ ↦ le_abs_self _)
        _ ≤ Real.sqrt (2 * r) * Real.sqrt (sliceSq x) := by
            rw [hval1, hval2] at hcs; exact hcs
    have hsq := pow_le_pow_left₀ (condSlice_nonneg g γ r x) hle_abs 2
    rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (hsliceSq_nn x)] at hsq
    exact hsq
  let W : ℝ × ℝ → ℝ := fun xy ↦ pairInd γ r xy.1 xy.2 * gClamp g xy.2 ^ 2
  have hW_int : Integrable W (μIoc.prod μIoc) := by
    refine Integrable.mono' (hg_sq_ioc.comp_snd (μ := μIoc))
      ((measurable_pairInd γ r).aestronglyMeasurable.mul (hg_ioc_meas.pow 2).comp_snd)
      (ae_of_all _ fun xy ↦ ?_)
    simp_rw [Real.norm_eq_abs]
    rw [abs_mul, abs_of_nonneg (pairInd_nonneg _ _ _ _), abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (sq_nonneg _) (pairInd_le_one γ r xy.1 xy.2)
  have hslice_int : Integrable (fun x : ℝ ↦ (2 * r) * sliceSq x) μIoc :=
    hW_int.integral_prod_left.const_mul (2 * r)
  have hcond_sq_int : Integrable (fun x : ℝ ↦ condSlice g γ r x ^ 2) μIoc :=
    integrable_of_abs_le ((measurable_condSlice hgL2 hgnn γ r).pow_const 2)
      (Real.sqrt (2 * r * M₂) ^ 2) (fun x ↦ by
        rw [abs_sq]
        have h1 := condSlice_nonneg g γ r x
        have h2 : condSlice g γ r x ≤ Real.sqrt (2 * r * M₂) :=
          condSlice_le_sqrt hgL2 hgnn hr0 hr1 x
        dsimp only [M₂]
        exact pow_le_pow_left₀ h1 h2 2)
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hmono := integral_mono hcond_sq_int hslice_int hpt_sq
  rw [integral_const_mul] at hmono
  have hfub : (∫ x : ℝ, sliceSq x ∂μIoc) = (2 * r) * M₂ := by
    change ∫ x : ℝ, (∫ y : ℝ, W (x, y) ∂μIoc) ∂μIoc = (2 * r) * M₂
    rw [integral_integral_swap hW_int]
    have hy_eval : ∀ y : ℝ, (∫ x : ℝ, W (x, y) ∂μIoc) = (2 * r) * gClamp g y ^ 2 := fun y ↦ by
      dsimp [W]
      rw [integral_mul_const, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral_pairInd_left hr0 hr1 y]
    simp_rw [hy_eval, integral_const_mul, hM₂_eq]
  rw [hfub] at hmono
  linarith

/-- Second-moment bound for `condSlice` under `densityMeasure g`. -/
theorem integral_densityMeasure_condSlice_sq_le {g : ℝ → ℝ}
    (hgL2 : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hgnn : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] g)
    {γ r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1 / 2) :
    let M₂ : ℝ := ∫ u in (0 : ℝ)..1, g u ^ 2
    ∫ x, condSlice g γ r x ^ 2 ∂(densityMeasure g) ≤
      M₂ * Real.sqrt M₂ * (2 * r) * Real.sqrt (2 * r) := by
  intro M₂
  have hM₂_nn : 0 ≤ M₂ := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  rw [integral_densityMeasure_eq hgL2 (fun x ↦ condSlice g γ r x ^ 2)]
  set B_pt : ℝ := Real.sqrt (2 * r * M₂)
  have hB_pt_nn : 0 ≤ B_pt := Real.sqrt_nonneg _
  have hg_ioc : Integrable (gClamp g) μIoc :=
    (integrable_gClamp hgL2 hgnn).mono_measure Measure.restrict_le_self
  have hg_sq_ioc : Integrable (fun x : ℝ ↦ gClamp g x ^ 2) μIoc :=
    (integrable_gClamp_sq hgL2 hgnn).mono_measure Measure.restrict_le_self
  have hg_ioc_meas : AEStronglyMeasurable (gClamp g) μIoc :=
    (aestronglyMeasurable_gClamp hgL2.aestronglyMeasurable).mono_measure Measure.restrict_le_self
  have hslice_meas : AEStronglyMeasurable (condSlice g γ r) μIoc :=
    (measurable_condSlice hgL2 hgnn γ r).aestronglyMeasurable
  have hslice_sq_ioc : Integrable (fun x : ℝ ↦ condSlice g γ r x ^ 2) μIoc :=
    integrable_of_abs_le ((measurable_condSlice hgL2 hgnn γ r).pow_const 2) (B_pt ^ 2)
      (fun x ↦ by
        rw [abs_sq]
        have h1 := condSlice_nonneg g γ r x
        have h2 : condSlice g γ r x ≤ B_pt := condSlice_le_sqrt hgL2 hgnn hr0 hr1 x
        exact pow_le_pow_left₀ h1 h2 2)
  have hprod_int : Integrable (fun x : ℝ ↦ gClamp g x * condSlice g γ r x) μIoc :=
    integrable_mul_of_sq hg_ioc_meas hslice_meas hg_sq_ioc hslice_sq_ioc
  have hsq_int : Integrable (fun x : ℝ ↦ gClamp g x * condSlice g γ r x ^ 2) μIoc := by
    refine Integrable.mono' (hg_ioc.const_mul (B_pt ^ 2))
      (hg_ioc_meas.mul (hslice_meas.pow 2)) (ae_of_all _ fun x ↦ ?_)
    have h1 := condSlice_nonneg g γ r x
    have h2 : condSlice g γ r x ≤ B_pt := condSlice_le_sqrt hgL2 hgnn hr0 hr1 x
    have hg_nn := gClamp_nonneg g x
    simp_rw [Real.norm_eq_abs]
    rw [abs_mul, abs_of_nonneg hg_nn, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1 h2 2) hg_nn).trans_eq (mul_comm _ _)
  have hmono1 : ∫ x : ℝ, gClamp g x * condSlice g γ r x ^ 2 ∂μIoc ≤
      B_pt * ∫ x : ℝ, gClamp g x * condSlice g γ r x ∂μIoc := by
    rw [← integral_const_mul]
    refine integral_mono hsq_int (hprod_int.const_mul B_pt) fun x ↦ ?_
    have h1 := condSlice_nonneg g γ r x
    have h2 : condSlice g γ r x ≤ B_pt := condSlice_le_sqrt hgL2 hgnn hr0 hr1 x
    have hg_nn := gClamp_nonneg g x
    have hprod_nn : 0 ≤ gClamp g x * condSlice g γ r x := mul_nonneg hg_nn h1
    nlinarith
  have hcs := integral_abs_mul_le_sqrt_mul_sqrt hg_ioc_meas hslice_meas hg_sq_ioc hslice_sq_ioc
  have hle_abs : ∫ x : ℝ, gClamp g x * condSlice g γ r x ∂μIoc ≤
      ∫ x : ℝ, |gClamp g x * condSlice g γ r x| ∂μIoc :=
    integral_mono hprod_int hprod_int.abs (fun _ ↦ le_abs_self _)
  have hval_g : ∫ x : ℝ, gClamp g x ^ 2 ∂μIoc = M₂ := by
    dsimp only [M₂]
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self
      (gClamp_ae_eq_on_Icc hgnn)).mono fun x hx ↦ by dsimp only; rw [hx])
  have hval_s : Real.sqrt (∫ x : ℝ, condSlice g γ r x ^ 2 ∂μIoc) ≤
      Real.sqrt ((2 * r) ^ 2 * M₂) :=
    Real.sqrt_le_sqrt (by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      exact integral_condSlice_sq_le hgL2 hgnn hr0 hr1)
  have hbound2 : ∫ x : ℝ, gClamp g x * condSlice g γ r x ∂μIoc ≤
      Real.sqrt M₂ * Real.sqrt ((2 * r) ^ 2 * M₂) := by
    calc ∫ x : ℝ, gClamp g x * condSlice g γ r x ∂μIoc
        ≤ ∫ x : ℝ, |gClamp g x * condSlice g γ r x| ∂μIoc := hle_abs
      _ ≤ Real.sqrt (∫ x : ℝ, gClamp g x ^ 2 ∂μIoc) *
            Real.sqrt (∫ x : ℝ, condSlice g γ r x ^ 2 ∂μIoc) := hcs
      _ = Real.sqrt M₂ * Real.sqrt (∫ x : ℝ, condSlice g γ r x ^ 2 ∂μIoc) := by rw [hval_g]
      _ ≤ Real.sqrt M₂ * Real.sqrt ((2 * r) ^ 2 * M₂) :=
          mul_le_mul_of_nonneg_left hval_s (Real.sqrt_nonneg _)
  have hid : B_pt * (Real.sqrt M₂ * Real.sqrt ((2 * r) ^ 2 * M₂)) =
      M₂ * Real.sqrt M₂ * (2 * r) * Real.sqrt (2 * r) := by
    have hr2_nn : 0 ≤ 2 * r := by linarith
    have h1 : B_pt = Real.sqrt (2 * r) * Real.sqrt M₂ := Real.sqrt_mul hr2_nn M₂
    have h2 : Real.sqrt ((2 * r) ^ 2 * M₂) = (2 * r) * Real.sqrt M₂ := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr2_nn]
    rw [h1, h2]
    calc (Real.sqrt (2 * r) * Real.sqrt M₂) * (Real.sqrt M₂ * ((2 * r) * Real.sqrt M₂))
        = (Real.sqrt M₂ * Real.sqrt M₂) * Real.sqrt M₂ * (2 * r) * Real.sqrt (2 * r) := by ring
      _ = M₂ * Real.sqrt M₂ * (2 * r) * Real.sqrt (2 * r) := by
          rw [Real.mul_self_sqrt hM₂_nn]
  calc ∫ x : ℝ, gClamp g x * condSlice g γ r x ^ 2 ∂μIoc
      ≤ B_pt * ∫ x : ℝ, gClamp g x * condSlice g γ r x ∂μIoc := hmono1
    _ ≤ B_pt * (Real.sqrt M₂ * Real.sqrt ((2 * r) ^ 2 * M₂)) :=
        mul_le_mul_of_nonneg_left hbound2 hB_pt_nn
    _ = M₂ * Real.sqrt M₂ * (2 * r) * Real.sqrt (2 * r) := hid

/-- Factorized triple expectation for shared first coordinate under i.i.d. laws. -/
theorem integral_triple_indep
    {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (g : ℝ → ℝ)
    (hgL2 : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hgnn : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] g)
    (hg1 : ∫ x in (0 : ℝ)..1, g x = 1)
    (X : ℕ → Ω → ℝ) (hXm : ∀ n : ℕ, Measurable (X n))
    (hXind : ProbabilityTheory.iIndepFun X ℙ)
    (hXunif : ∀ n : ℕ, 1 ≤ n → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ℙ.real {ω | X n ω < t} = ∫ x in (0 : ℝ)..t, g x)
    {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (φ ψ : ℝ → ℝ → ℝ) (hφ_meas : Measurable (Function.uncurry φ))
    (hψ_meas : Measurable (Function.uncurry ψ))
    (hφ_bdd : ∀ x y : ℝ, |φ x y| ≤ 2) (hψ_bdd : ∀ x z : ℝ, |ψ x z| ≤ 2) :
    ∫ ω, φ (X a ω) (X b ω) * ψ (X a ω) (X c ω) ∂ℙ =
      ∫ x, (∫ y, φ x y ∂(densityMeasure g)) * (∫ z, ψ x z ∂(densityMeasure g))
        ∂(densityMeasure g) := by
  have hprob_ν : IsProbabilityMeasure (densityMeasure g) :=
    isProbabilityMeasure_densityMeasure g hgL2 hgnn hg1
  have hmap_a := measure_map_eq_withDensity_of_cdf ℙ g hgL2 hgnn hg1 (X a) (hXm a) (hXunif a ha)
  have hmap_b := measure_map_eq_withDensity_of_cdf ℙ g hgL2 hgnn hg1 (X b) (hXm b) (hXunif b hb)
  have hmap_c := measure_map_eq_withDensity_of_cdf ℙ g hgL2 hgnn hg1 (X c) (hXm c) (hXunif c hc)
  have hmap_ab : Measure.map (fun ω ↦ (X a ω, X b ω)) ℙ =
      (densityMeasure g).prod (densityMeasure g) := by
    rw [(hXind.indepFun hab).map_prod_eq_prod_map_map (hXm a).aemeasurable (hXm b).aemeasurable,
      hmap_a, hmap_b]
  have hmap_abc : Measure.map (fun ω ↦ ((X a ω, X b ω), X c ω)) ℙ =
      ((densityMeasure g).prod (densityMeasure g)).prod (densityMeasure g) := by
    rw [(hXind.indepFun_prodMk hXm a b c hac hbc).map_prod_eq_prod_map_map
      ((hXm a).prodMk (hXm b)).aemeasurable (hXm c).aemeasurable, hmap_ab, hmap_c]
  let Ψ : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ φ q.1.1 q.1.2 * ψ q.1.1 q.2
  have hΨ_meas : Measurable Ψ :=
    (hφ_meas.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_fst))).mul
      (hψ_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hΨ_int : Integrable Ψ
      (((densityMeasure g).prod (densityMeasure g)).prod (densityMeasure g)) :=
    integrable_of_abs_le hΨ_meas 4 (fun q ↦ by
      rw [abs_mul]
      exact (mul_le_mul (hφ_bdd q.1.1 q.1.2) (hψ_bdd q.1.1 q.2) (abs_nonneg _)
        (by norm_num)).trans_eq (by norm_num))
  change ∫ ω, Ψ ((X a ω, X b ω), X c ω) ∂ℙ = _
  rw [← integral_map (((hXm a).prodMk (hXm b)).prodMk (hXm c)).aemeasurable
    hΨ_meas.aestronglyMeasurable, hmap_abc, integral_prod Ψ hΨ_int]
  dsimp only [Ψ]
  simp_rw [integral_const_mul]
  have hF_meas : Measurable
      (fun x : ℝ × ℝ ↦ φ x.1 x.2 * ∫ a : ℝ, ψ x.1 a ∂(densityMeasure g)) :=
    (hφ_meas.comp (measurable_fst.prodMk measurable_snd)).mul
      (hψ_meas.stronglyMeasurable.integral_prod_right.measurable.comp measurable_fst)
  have hF_int : Integrable
      (fun x : ℝ × ℝ ↦ φ x.1 x.2 * ∫ a : ℝ, ψ x.1 a ∂(densityMeasure g))
      ((densityMeasure g).prod (densityMeasure g)) :=
    integrable_of_abs_le hF_meas 4 (fun x ↦ by
      rw [abs_mul]
      have h1 : |φ x.1 x.2| ≤ 2 := hφ_bdd x.1 x.2
      have h2 : |∫ a : ℝ, ψ x.1 a ∂(densityMeasure g)| ≤ 2 := by
        have hnorm := norm_integral_le_of_norm_le_const (μ := densityMeasure g)
          (f := fun a ↦ ψ x.1 a) (C := 2) (ae_of_all _ fun a ↦ by
            rw [Real.norm_eq_abs]; exact hψ_bdd x.1 a)
        simpa [probReal_univ] using hnorm
      exact (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)).trans_eq (by norm_num))
  rw [integral_prod _ hF_int]
  exact integral_congr_ae (ae_of_all _ fun x ↦
    integral_mul_const (∫ z : ℝ, ψ x z ∂(densityMeasure g)) (fun y ↦ φ x y))


end Papers.arxiv_2404_16542
