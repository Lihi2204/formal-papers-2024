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
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic
import TauCeti.Probability.Cdf
import TauCeti.Probability.Density

/-!
# Clamped $L^2([0, 1])$ Density Measures and Product Space Helpers

Defines the clamped probability density `gClamp g`, the induced probability measure
`densityMeasure g` on $\mathbb{R}$, and the canonical i.i.d. product measure `iidMeasure g` on
$\mathbb{N} \to \mathbb{R}$, together with $L^2$ Cauchy--Schwarz and $1$-periodic extension
helpers.

## Main declarations

- `gClamp`
- `gClamp_def`
- `gClamp_nonneg`
- `gClamp_eq_zero_of_not_mem`
- `gClamp_ae_eq_on_Icc`
- `integrable_of_abs_le`
- `aestronglyMeasurable_gClamp`
- `integrable_gClamp`
- `integrable_gClamp_sq`
- `integral_gClamp_eq_one`
- `densityMeasure`
- `densityMeasure_def`
- `isProbabilityMeasure_densityMeasure`
- `measure_map_eq_withDensity_of_cdf`
- `iidMeasure`
- `iidMeasure_def`
- `isProbabilityMeasure_iidMeasure`
- `iIndepFun_iidMeasure`
- `iidMeasure_eval_lt`
- `integrable_mul_of_sq`
- `integral_abs_mul_le_sqrt_mul_sqrt`
- `periodicModOne_ae_eq_of_ae_eq_on_Icc`
- `aestronglyMeasurable_periodicModOne_gClamp`
- `intervalIntegral_periodicModOne_gClamp_sq`
- `integrableOn_periodicModOne_gClamp_sq_Icc`
- `aestronglyMeasurable_comp_sub`

## Source correspondence

- `main.tex`, Section 1 (`\label{wish_thm_}`) and Section 2.1.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2404_16542

/-! ### 1. Clamped density, law identification, and canonical i.i.d. product measure -/

/-- Nonnegative extension of a function $g : \mathbb{R} \to \mathbb{R}$ clamped to $[0, 1]$ and
vanishing outside $[0, 1]$. -/
noncomputable def gClamp (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ∈ Set.Icc (0 : ℝ) 1 then max (g x) 0 else 0

/-- Definitional equality for `gClamp`. -/
theorem gClamp_def (g : ℝ → ℝ) (x : ℝ) :
    gClamp g x = if x ∈ Set.Icc (0 : ℝ) 1 then max (g x) 0 else 0 :=
  rfl

/-- Pointwise nonnegativity of `gClamp g`. -/
theorem gClamp_nonneg (g : ℝ → ℝ) (x : ℝ) : 0 ≤ gClamp g x := by
  rw [gClamp_def]
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

/-- Vanishing of `gClamp g` outside $[0, 1]$. -/
theorem gClamp_eq_zero_of_not_mem {g : ℝ → ℝ} {x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 1) :
    gClamp g x = 0 := by
  rw [gClamp_def]
  split_ifs
  rfl

/-- On $[0, 1]$, `gClamp g` agrees almost everywhere with $g$ whenever $g \ge 0$ a.e. on
$[0, 1]$. -/
theorem gClamp_ae_eq_on_Icc {g : ℝ → ℝ}
    (hgnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)] g) :
    gClamp g =ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)] g := by
  filter_upwards [ae_restrict_mem measurableSet_Icc, hgnn] with x hx1 hx2
  rw [gClamp_def]
  split_ifs
  exact max_eq_left hx2

private noncomputable abbrev μIoc : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)

/-- Total mass of `volume.restrict (Set.Ioc 0 1)` equals $1$. -/
private lemma μIoc_real_univ :
    (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)).real Set.univ = 1 := by
  rw [measureReal_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc,
    sub_zero]
  simp

/-- Integrability on a finite measure space from measurability and a uniform bound. -/
theorem integrable_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)

/-- Global `AEStronglyMeasurable` property of `gClamp g`. -/
theorem aestronglyMeasurable_gClamp {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    AEStronglyMeasurable (gClamp g) volume := by
  let g' : ℝ → ℝ := hg.mk g
  have hg'_meas : Measurable (gClamp g') := by
    have heq : gClamp g' = Set.indicator (Set.Icc (0 : ℝ) 1) (fun x ↦ max (g' x) 0) := by
      ext x
      rw [gClamp_def, Set.indicator_apply]
    rw [heq]
    exact (hg.stronglyMeasurable_mk.measurable.max measurable_const).indicator measurableSet_Icc
  have hae_res : ∀ᵐ x ∂volume, x ∈ Set.Icc (0 : ℝ) 1 → g x = g' x :=
    (ae_restrict_iff' measurableSet_Icc).mp hg.ae_eq_mk
  refine hg'_meas.aestronglyMeasurable.congr ?_
  filter_upwards [hae_res] with x hx
  by_cases hmem : x ∈ Set.Icc (0 : ℝ) 1
  · simp only [gClamp_def, hmem, ↓reduceIte, hx hmem]
  · rw [gClamp_eq_zero_of_not_mem hmem, gClamp_eq_zero_of_not_mem hmem]

/-- Global integrability of `gClamp g`. -/
theorem integrable_gClamp {g : ℝ → ℝ}
    (hgL2 : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hgnn : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] g) :
    Integrable (gClamp g) volume := by
  have hon : IntegrableOn (gClamp g) (Set.Icc (0 : ℝ) 1) volume :=
    (hgL2.integrable one_le_two).congr (gClamp_ae_eq_on_Icc hgnn).symm
  exact hon.integrable_of_ae_notMem_eq_zero (ae_of_all _ fun _ hx ↦ gClamp_eq_zero_of_not_mem hx)

/-- Global square integrability of `gClamp g`. -/
theorem integrable_gClamp_sq {g : ℝ → ℝ}
    (hgL2 : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hgnn : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] g) :
    Integrable (fun x : ℝ ↦ gClamp g x ^ 2) volume := by
  have hsq_on : IntegrableOn (fun x : ℝ ↦ gClamp g x ^ 2) (Set.Icc (0 : ℝ) 1) volume :=
    hgL2.integrable_sq.congr ((gClamp_ae_eq_on_Icc hgnn).mono fun x hx ↦ by dsimp only; rw [hx])
  refine hsq_on.integrable_of_ae_notMem_eq_zero (ae_of_all _ fun x hx ↦ ?_)
  rw [gClamp_eq_zero_of_not_mem hx, sq, mul_zero]

/-- Unit total integral of `gClamp g` on $\mathbb{R}$. -/
theorem integral_gClamp_eq_one {g : ℝ → ℝ}
    (hgnn : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] g)
    (hg1 : ∫ x in (0 : ℝ)..1, g x = 1) :
    ∫ x : ℝ, gClamp g x ∂volume = 1 := by
  have hset : ∫ x : ℝ, gClamp g x ∂volume = ∫ x in Set.Icc (0 : ℝ) 1, gClamp g x ∂volume := by
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    rw [Set.indicator_apply]
    split_ifs with hx
    · rfl
    · exact gClamp_eq_zero_of_not_mem (g := g) hx
  rw [hset, integral_congr_ae (gClamp_ae_eq_on_Icc hgnn),
    setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le zero_le_one, hg1]

private lemma integral_gClamp_Iio {g : ℝ → ℝ}
    (hgnn : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] g)
    (hg1 : ∫ x in (0 : ℝ)..1, g x = 1) (t : ℝ) :
    ∫ x in Set.Iio t, gClamp g x ∂volume =
      if t < 0 then 0 else if t ≤ 1 then ∫ x in (0 : ℝ)..t, g x else 1 := by
  split_ifs with ht0 ht1
  · have hzero : (fun x : ℝ ↦ gClamp g x) =ᵐ[volume.restrict (Set.Iio t)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
      exact gClamp_eq_zero_of_not_mem (fun hmem ↦ by linarith [hmem.1, Set.mem_Iio.mp hx])
    rw [integral_congr_ae hzero, integral_zero]
  · have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨not_lt.mp ht0, ht1⟩
    have hcongr : ∀ x : ℝ, Set.indicator (Set.Iio t) (gClamp g) x =
        Set.indicator (Set.Ico (0 : ℝ) t) (gClamp g) x := fun x ↦ by
      simp only [Set.indicator_apply, Set.mem_Iio, Set.mem_Ico]
      by_cases hx0 : 0 ≤ x
      · by_cases hxt : x < t
        · simp [hx0, hxt]
        · simp [hx0, hxt]
      · have hnot : x ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ hx0 h.1
        rw [gClamp_eq_zero_of_not_mem hnot]
        simp [hx0]
    rw [← integral_indicator measurableSet_Iio, integral_congr_ae (ae_of_all _ hcongr),
      integral_indicator measurableSet_Ico]
    have hae_ico : gClamp g =ᵐ[volume.restrict (Set.Ico (0 : ℝ) t)] g :=
      ae_restrict_of_ae_restrict_of_subset
        (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht1))
        (gClamp_ae_eq_on_Icc hgnn)
    rw [integral_congr_ae hae_ico, setIntegral_congr_set Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le ht_mem.1]
  · have ht_gt : 1 < t := not_le.mp ht1
    have hcongr : ∀ x : ℝ, Set.indicator (Set.Iio t) (gClamp g) x = gClamp g x := fun x ↦ by
      rw [Set.indicator_apply]
      split_ifs with hx
      · rfl
      · exact (gClamp_eq_zero_of_not_mem (g := g) (fun hmem ↦ hx (hmem.2.trans_lt ht_gt))).symm
    rw [← integral_indicator measurableSet_Iio, integral_congr_ae (ae_of_all _ hcongr),
      integral_gClamp_eq_one hgnn hg1]

/-- Probability measure on $\mathbb{R}$ with Lebesgue density `gClamp g`. -/
noncomputable def densityMeasure (g : ℝ → ℝ) : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.withDensity (fun x ↦ ENNReal.ofReal (gClamp g x))

/-- Definitional equality for `densityMeasure`. -/
theorem densityMeasure_def (g : ℝ → ℝ) :
    densityMeasure g = MeasureTheory.volume.withDensity (fun x ↦ ENNReal.ofReal (gClamp g x)) :=
  rfl

/-- For any $g \in L^2([0, 1])$ that is a.e. nonnegative on $[0, 1]$ with $\int_0^1 g = 1$,
`densityMeasure g` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_densityMeasure (g : ℝ → ℝ)
    (hgL2 : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hgnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)] g)
    (hg1 : ∫ x in (0 : ℝ)..1, g x = 1) :
    MeasureTheory.IsProbabilityMeasure (densityMeasure g) where
  measure_univ := by
    rw [densityMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_gClamp hgL2 hgnn)
        (ae_of_all _ (gClamp_nonneg g)),
      integral_gClamp_eq_one hgnn hg1, ENNReal.ofReal_one]

/-- Law identification from cumulative distribution functions on $[0, 1]$: if
$Y : \Omega \to \mathbb{R}$ is measurable and satisfies
$\mathbb{P}(Y < t) = \int_0^t g(x)\,\mathrm{d}x$ for all $t \in [0, 1]$, then the pushforward law
`Measure.map Y ℙ` equals `densityMeasure g`. -/
theorem measure_map_eq_withDensity_of_cdf
    {Ω : Type*} [MeasurableSpace Ω] (ℙ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure ℙ]
    (g : ℝ → ℝ)
    (hgL2 : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hgnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)] g)
    (hg1 : ∫ x in (0 : ℝ)..1, g x = 1)
    (Y : Ω → ℝ) (hYm : Measurable Y)
    (hY : ∀ t ∈ Set.Icc (0 : ℝ) 1, ℙ.real {ω | Y ω < t} = ∫ x in (0 : ℝ)..t, g x) :
    MeasureTheory.Measure.map Y ℙ = densityMeasure g := by
  have hprob : IsProbabilityMeasure (densityMeasure g) :=
    isProbabilityMeasure_densityMeasure g hgL2 hgnn hg1
  have hprob_map : IsProbabilityMeasure (Measure.map Y ℙ) :=
    ⟨by rw [Measure.map_apply hYm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hIio : ∀ t : ℝ, (Measure.map Y ℙ) (Set.Iio t) = (densityMeasure g) (Set.Iio t) := by
    intro t
    rw [← measureReal_eq_measureReal_iff]
    have hdens : (densityMeasure g).real (Set.Iio t) = ∫ x in Set.Iio t, gClamp g x ∂volume := by
      rw [densityMeasure_def, measureReal_def, withDensity_apply _ measurableSet_Iio,
        ← ofReal_integral_eq_lintegral_ofReal (integrable_gClamp hgL2 hgnn).integrableOn
          (ae_of_all _ (gClamp_nonneg g)),
        ENNReal.toReal_ofReal (integral_nonneg (gClamp_nonneg g))]
    have hmap_real : (Measure.map Y ℙ).real (Set.Iio t) = ℙ.real {ω | Y ω < t} := by
      rw [measureReal_def, Measure.map_apply hYm measurableSet_Iio]
      rfl
    rw [hdens, hmap_real, integral_gClamp_Iio hgnn hg1 t]
    split_ifs with ht0 ht1
    · have hsub : {ω | Y ω < t} ⊆ {ω | Y ω < 0} := fun ω hω ↦ lt_trans hω ht0
      have h0 : ℙ.real {ω | Y ω < 0} = 0 := by
        rw [hY 0 ⟨le_rfl, zero_le_one⟩, intervalIntegral.integral_same]
      exact le_antisymm ((measureReal_mono hsub).trans_eq h0) measureReal_nonneg
    · exact hY t ⟨not_lt.mp ht0, ht1⟩
    · have hsub : {ω | Y ω < 1} ⊆ {ω | Y ω < t} := fun ω hω ↦ lt_trans hω (not_le.mp ht1)
      have h1 : ℙ.real {ω | Y ω < 1} = 1 := by
        rw [hY 1 ⟨zero_le_one, le_rfl⟩, hg1]
      exact le_antisymm ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
        (h1.symm.trans_le (measureReal_mono hsub))
  refine Measure.ext_of_Iic (Measure.map Y ℙ) (densityMeasure g) fun x ↦ ?_
  let s : ℕ → Set ℝ := fun k ↦ Set.Iio (x + 1 / (k + 1 : ℝ))
  have hs_eq : Set.Iic x = ⋂ k : ℕ, s k := by
    ext y
    simp only [Set.mem_Iic, Set.mem_iInter, Set.mem_Iio, s]
    refine ⟨fun hy k ↦ lt_of_le_of_lt hy (lt_add_of_pos_right x (by positivity)), fun hy ↦ ?_⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    exact (hy k).le.trans (add_le_add_right hk.le x)
  have hs_anti : Antitone s := fun a b hab ↦ Set.Iio_subset_Iio (by gcongr)
  have hs_meas : ∀ k : ℕ, NullMeasurableSet (s k) (Measure.map Y ℙ) := fun k ↦
    measurableSet_Iio.nullMeasurableSet
  have hs_meas' : ∀ k : ℕ, NullMeasurableSet (s k) (densityMeasure g) := fun k ↦
    measurableSet_Iio.nullMeasurableSet
  have ht1 : Filter.Tendsto (fun k : ℕ ↦ (Measure.map Y ℙ) (s k)) Filter.atTop
      (nhds ((Measure.map Y ℙ) (Set.Iic x))) := by
    rw [hs_eq]
    exact tendsto_measure_iInter_atTop hs_meas hs_anti ⟨0, measure_ne_top _ _⟩
  have ht2 : Filter.Tendsto (fun k : ℕ ↦ (densityMeasure g) (s k)) Filter.atTop
      (nhds ((densityMeasure g) (Set.Iic x))) := by
    rw [hs_eq]
    exact tendsto_measure_iInter_atTop hs_meas' hs_anti ⟨0, measure_ne_top _ _⟩
  have hcongr : (fun k : ℕ ↦ (Measure.map Y ℙ) (s k)) =
      fun k : ℕ ↦ (densityMeasure g) (s k) := funext fun k ↦ hIio (x + 1 / (k + 1 : ℝ))
  rw [hcongr] at ht1
  exact tendsto_nhds_unique ht1 ht2

/-- Canonical infinite product probability measure on $\mathbb{N} \to \mathbb{R}$ for i.i.d.
random variables with density `gClamp g`. -/
noncomputable def iidMeasure (g : ℝ → ℝ) : MeasureTheory.Measure (ℕ → ℝ) :=
  MeasureTheory.Measure.infinitePi (fun _ ↦ densityMeasure g)

/-- Definitional equality for `iidMeasure`. -/
theorem iidMeasure_def (g : ℝ → ℝ) :
    iidMeasure g = MeasureTheory.Measure.infinitePi (fun _ ↦ densityMeasure g) :=
  rfl

/-- Under the standing density hypotheses on $g$, `iidMeasure g` is a probability measure. -/
theorem isProbabilityMeasure_iidMeasure (g : ℝ → ℝ)
    (hgL2 : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hgnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)] g)
    (hg1 : ∫ x in (0 : ℝ)..1, g x = 1) :
    MeasureTheory.IsProbabilityMeasure (iidMeasure g) := by
  have : ∀ _ : ℕ, IsProbabilityMeasure (densityMeasure g) := fun _ ↦
    isProbabilityMeasure_densityMeasure g hgL2 hgnn hg1
  rw [iidMeasure_def]
  infer_instance

/-- The coordinate projections $\omega \mapsto \omega(n)$ are mutually independent under
`iidMeasure g`. -/
theorem iIndepFun_iidMeasure (g : ℝ → ℝ)
    (hgL2 : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hgnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)] g)
    (hg1 : ∫ x in (0 : ℝ)..1, g x = 1) :
    ProbabilityTheory.iIndepFun (fun n (ω : ℕ → ℝ) ↦ ω n) (iidMeasure g) := by
  have hprob : ∀ _ : ℕ, IsProbabilityMeasure (densityMeasure g) := fun _ ↦
    isProbabilityMeasure_densityMeasure g hgL2 hgnn hg1
  rw [iidMeasure_def]
  exact @ProbabilityTheory.iIndepFun_infinitePi ℕ (fun _ ↦ ℝ) _ (fun _ ↦ ℝ) _
    (fun _ ↦ densityMeasure g) hprob (fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)

/-- Marginal cumulative distribution identity for coordinate projections under `iidMeasure g`. -/
theorem iidMeasure_eval_lt (g : ℝ → ℝ)
    (hgL2 : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hgnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)] g)
    (hg1 : ∫ x in (0 : ℝ)..1, g x = 1)
    (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (iidMeasure g).real {ω | ω n < t} = ∫ x in (0 : ℝ)..t, g x := by
  have hprob : ∀ _ : ℕ, IsProbabilityMeasure (densityMeasure g) := fun _ ↦
    isProbabilityMeasure_densityMeasure g hgL2 hgnn hg1
  have hmp : MeasurePreserving (Function.eval n) (iidMeasure g) (densityMeasure g) := by
    rw [iidMeasure_def]
    exact @measurePreserving_eval_infinitePi ℕ (fun _ ↦ ℝ) _
      (fun _ ↦ densityMeasure g) hprob n
  have hpre : {ω : ℕ → ℝ | ω n < t} = (Function.eval n) ⁻¹' Set.Iio t := rfl
  rw [hpre, hmp.measureReal_preimage measurableSet_Iio.nullMeasurableSet, densityMeasure_def,
    measureReal_def, withDensity_apply _ measurableSet_Iio,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_gClamp hgL2 hgnn).integrableOn
      (ae_of_all _ (gClamp_nonneg g)),
    ENNReal.toReal_ofReal (integral_nonneg (gClamp_nonneg g)),
    integral_gClamp_Iio hgnn hg1 t]
  have hnot : ¬(t < 0) := not_lt.mpr ht.1
  simp only [hnot, ht.2, ↓reduceIte]

/-! ### 2. Elementary L² Cauchy–Schwarz and 1-periodic extension helpers -/

/-- Product integrability from square integrability of both factors. -/
theorem integrable_mul_of_sq {μ : Measure ℝ} {f h : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f μ) (hh_meas : AEStronglyMeasurable h μ)
    (hf : Integrable (fun x ↦ f x ^ 2) μ) (hh : Integrable (fun x ↦ h x ^ 2) μ) :
    Integrable (fun x ↦ f x * h x) μ := by
  refine Integrable.mono' ((hf.add hh).const_mul (1 / 2)) (hf_meas.mul hh_meas)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  change |f x| * |h x| ≤ 1 / 2 * (f x ^ 2 + h x ^ 2)
  nlinarith [sq_nonneg (|f x| - |h x|), sq_abs (f x), sq_abs (h x)]

/-- Cauchy--Schwarz inequality $\int |f h| \le \sqrt{\int f^2}\sqrt{\int h^2}$. -/
theorem integral_abs_mul_le_sqrt_mul_sqrt {μ : Measure ℝ} {f h : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f μ) (hh_meas : AEStronglyMeasurable h μ)
    (hf : Integrable (fun x ↦ f x ^ 2) μ) (hh : Integrable (fun x ↦ h x ^ 2) μ) :
    ∫ x, |f x * h x| ∂μ ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, h x ^ 2 ∂μ) := by
  set A : ℝ := ∫ x, f x ^ 2 ∂μ
  set B : ℝ := ∫ x, h x ^ 2 ∂μ
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hae : (fun x ↦ f x ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hf).mp hA0.symm
    have hprod_ae : (fun x ↦ |f x * h x|) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
      hae.mono fun x hx ↦ by dsimp only; simp [sq_eq_zero_iff.mp hx]
    rw [integral_congr_ae hprod_ae, integral_zero, ← hA0, Real.sqrt_zero, zero_mul]
  · rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
    · have hae : (fun x ↦ h x ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hh).mp hB0.symm
      have hprod_ae : (fun x ↦ |f x * h x|) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
        hae.mono fun x hx ↦ by dsimp only; simp [sq_eq_zero_iff.mp hx]
      rw [integral_congr_ae hprod_ae, integral_zero, ← hB0, Real.sqrt_zero, mul_zero]
    · set α : ℝ := Real.sqrt (B / A)
      have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hB_pos hA_pos)
      have hpt : ∀ x : ℝ, |f x * h x| ≤ (α / 2) * f x ^ 2 + (1 / (2 * α)) * h x ^ 2 := fun x ↦ by
        have h1 : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα_pos.le
        have h2 : (Real.sqrt α)⁻¹ * (Real.sqrt α)⁻¹ = α⁻¹ := by rw [← mul_inv, h1]
        have hsq : 0 ≤ (Real.sqrt α * |f x| - (Real.sqrt α)⁻¹ * |h x|) ^ 2 := sq_nonneg _
        have hexp : (Real.sqrt α * |f x| - (Real.sqrt α)⁻¹ * |h x|) ^ 2 =
            α * f x ^ 2 - 2 * (|f x| * |h x|) + α⁻¹ * h x ^ 2 := by
          calc (Real.sqrt α * |f x| - (Real.sqrt α)⁻¹ * |h x|) ^ 2
              = (Real.sqrt α * Real.sqrt α) * |f x| ^ 2 -
                  2 * ((Real.sqrt α * (Real.sqrt α)⁻¹) * (|f x| * |h x|)) +
                  ((Real.sqrt α)⁻¹ * (Real.sqrt α)⁻¹) * |h x| ^ 2 := by ring
            _ = α * f x ^ 2 - 2 * (1 * (|f x| * |h x|)) + α⁻¹ * h x ^ 2 := by
                rw [h1, h2, sq_abs, sq_abs, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hα_pos)]
            _ = α * f x ^ 2 - 2 * (|f x| * |h x|) + α⁻¹ * h x ^ 2 := by ring
        have hdiv : (1 / (2 * α)) * h x ^ 2 = (1 / 2) * (α⁻¹ * h x ^ 2) := by ring
        rw [abs_mul, hdiv]
        linarith
      have hbound_int : Integrable (fun x ↦ (α / 2) * f x ^ 2 + (1 / (2 * α)) * h x ^ 2) μ :=
        (hf.const_mul _).add (hh.const_mul _)
      have hmono := integral_mono (integrable_mul_of_sq hf_meas hh_meas hf hh).abs hbound_int hpt
      rw [integral_add (hf.const_mul _) (hh.const_mul _), integral_const_mul,
        integral_const_mul] at hmono
      have hid : (α / 2) * A + (1 / (2 * α)) * B = Real.sqrt A * Real.sqrt B := by
        have h_eq1 : α * A = Real.sqrt A * Real.sqrt B := by
          rw [show α = Real.sqrt B / Real.sqrt A from Real.sqrt_div hB_nn A]
          field_simp [Real.sqrt_ne_zero'.mpr hA_pos]
          exact (Real.sq_sqrt hA_nn).symm
        have h_eq2 : α⁻¹ * B = Real.sqrt A * Real.sqrt B := by
          rw [show α = Real.sqrt B / Real.sqrt A from Real.sqrt_div hB_nn A, inv_div]
          field_simp [Real.sqrt_ne_zero'.mpr hB_pos]
          exact (Real.sq_sqrt hB_nn).symm
        calc (α / 2) * A + (1 / (2 * α)) * B
            = (1 / 2) * (α * A) + (1 / 2) * (α⁻¹ * B) := by ring
          _ = Real.sqrt A * Real.sqrt B := by rw [h_eq1, h_eq2]; ring
      exact hmono.trans_eq hid

/-- Congruence of $1$-periodic extensions from a.e. equality on $[0, 1]$. -/
theorem periodicModOne_ae_eq_of_ae_eq_on_Icc {f₁ f₂ : ℝ → ℝ}
    (hae : f₁ =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] f₂) :
    Real.periodicModOne f₁ =ᵐ[volume] Real.periodicModOne f₂ := by
  change ∀ᵐ x ∂volume, Real.periodicModOne f₁ x = Real.periodicModOne f₂ x
  rw [ae_iff]
  let S : Set ℝ := {y : ℝ | y ∈ Set.Ico (0 : ℝ) 1 ∧ f₁ y ≠ f₂ y}
  have hS : volume S = 0 := by
    have hae' : ∀ᵐ y ∂volume, y ∈ Set.Icc (0 : ℝ) 1 → f₁ y = f₂ y :=
      (ae_restrict_iff' measurableSet_Icc).mp hae
    rw [ae_iff] at hae'
    refine measure_mono_null (fun y hy ↦ ?_) hae'
    simp only [Set.mem_ofPred_eq, not_imp, S] at hy ⊢
    exact ⟨Set.Ico_subset_Icc_self hy.1, hy.2⟩
  have hsub : {x : ℝ | ¬Real.periodicModOne f₁ x = Real.periodicModOne f₂ x} ⊆
      ⋃ k : ℤ, (fun y : ℝ ↦ y + (k : ℝ)) '' S := by
    intro x hx
    rw [Set.mem_ofPred_eq, Real.periodicModOne_def, Real.periodicModOne_def] at hx
    exact Set.mem_iUnion.mpr ⟨⌊x⌋, Int.fract x, ⟨⟨Int.fract_nonneg x, Int.fract_lt_one x⟩, hx⟩,
      Int.fract_add_floor x⟩
  refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
  have himg : (fun y : ℝ ↦ y + (k : ℝ)) '' S = (fun x : ℝ ↦ x + (-(k : ℝ))) ⁻¹' S := by
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, hyx⟩
      rw [← hyx]
      simpa [Set.mem_preimage] using hy
    · intro hx
      exact ⟨x + (-(k : ℝ)), hx, by ring⟩
  rw [himg, (measurePreserving_add_right volume (-(k : ℝ))).measure_preimage
    (NullMeasurableSet.of_null hS)]
  exact hS

/-- Global `AEStronglyMeasurable` property of `Real.periodicModOne (gClamp g)`. -/
theorem aestronglyMeasurable_periodicModOne_gClamp {g : ℝ → ℝ}
    (hgL2 : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hgnn : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] g) :
    AEStronglyMeasurable (Real.periodicModOne (gClamp g)) volume :=
  Real.aestronglyMeasurable_periodicModOne_of_integrableOn
    ((hgL2.integrable one_le_two).congr (gClamp_ae_eq_on_Icc hgnn).symm)

/-- Unit-interval square integrability and $L^2$ norm of `Real.periodicModOne (gClamp g)`. -/
theorem intervalIntegral_periodicModOne_gClamp_sq {g : ℝ → ℝ}
    (hgL2 : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hgnn : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] g) (t : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ Real.periodicModOne (gClamp g) (x + t) ^ 2) volume 0 1 ∧
      ∫ x in (0 : ℝ)..1, Real.periodicModOne (gClamp g) (x + t) ^ 2 =
        ∫ x in (0 : ℝ)..1, g x ^ 2 := by
  let h : ℝ → ℝ := fun x ↦ Real.periodicModOne (gClamp g) x ^ 2
  have hh_per : Function.Periodic h 1 := fun x ↦ by
    simp only [h, Real.periodicModOne_add_one]
  have h1_ioc : Real.periodicModOne (gClamp g) =ᵐ[μIoc] g :=
    ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self
      ((Real.periodicModOne_ae_eq_on_Icc (gClamp g)).trans (gClamp_ae_eq_on_Icc hgnn))
  have hh_on_01 : IntegrableOn h (Set.Ioc (0 : ℝ) 1) volume := by
    have hcongr : h =ᵐ[μIoc] fun x ↦ g x ^ 2 := h1_ioc.mono fun x hx ↦ by simp only [h, hx]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
        hgL2.integrable_sq)).congr hcongr.symm
  have hh_val_01 : ∫ x in (0 : ℝ)..1, h x = ∫ x in (0 : ℝ)..1, g x ^ 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    exact integral_congr_ae (h1_ioc.mono fun x hx ↦ by simp only [h, hx])
  have hh_int_all : ∀ a b : ℝ, IntervalIntegrable h volume a b := by
    have h01 : IntervalIntegrable h volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hh_on_01
    exact fun a b ↦ hh_per.intervalIntegrable₀ one_ne_zero (by simpa using h01) a b
  refine ⟨?_, ?_⟩
  · simpa [h, add_comm] using (hh_int_all (0 + t) (1 + t)).comp_add_right t
  · rw [intervalIntegral.integral_comp_add_right h t, zero_add, add_comm 1 t,
      hh_per.intervalIntegral_add_eq t 0, zero_add, hh_val_01]

/-- Square integrability of `Real.periodicModOne (gClamp g)` on $[0, 1]$. -/
theorem integrableOn_periodicModOne_gClamp_sq_Icc {g : ℝ → ℝ}
    (hgL2 : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hgnn : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] g) {a b : ℝ} (hab : a ≤ b) :
    IntegrableOn (fun x : ℝ ↦ Real.periodicModOne (gClamp g) x ^ 2) (Set.Icc a b) volume := by
  rw [← intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  let h : ℝ → ℝ := fun x ↦ Real.periodicModOne (gClamp g) x ^ 2
  have hh_per : Function.Periodic h 1 := fun x ↦ by
    simp only [h, Real.periodicModOne_add_one]
  have h01 : IntervalIntegrable h volume 0 1 := by
    simpa [h] using (intervalIntegral_periodicModOne_gClamp_sq hgL2 hgnn 0).1
  exact hh_per.intervalIntegrable₀ one_ne_zero (by simpa using h01) a b

/-- Product `AEStronglyMeasurable` property of $(x, y) \mapsto f(x - y)$. -/
theorem aestronglyMeasurable_comp_sub {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    (μ ν : Measure ℝ) [SFinite μ] (hμ : μ ≪ volume) [SigmaFinite ν] :
    AEStronglyMeasurable (fun p : ℝ × ℝ ↦ f (p.1 - p.2)) (μ.prod ν) := by
  let f₀ : ℝ → ℝ := hf.mk f
  have hf₀_meas : Measurable (fun p : ℝ × ℝ ↦ f₀ (p.1 - p.2)) :=
    hf.stronglyMeasurable_mk.measurable.comp (measurable_fst.sub measurable_snd)
  have hnull : volume {u : ℝ | f u ≠ f₀ u} = 0 := by rw [← ae_iff]; exact hf.ae_eq_mk
  obtain ⟨M₀, hM₀_sub, hM₀_meas, hM₀_vol⟩ := exists_measurable_superset_of_null hnull
  let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 - p.2 ∈ M₀}
  have hE_meas : MeasurableSet E := hM₀_meas.preimage (measurable_fst.sub measurable_snd)
  have hE_prod : (μ.prod ν) E = 0 := by
    rw [Measure.prod_apply_symm hE_meas]
    have hzero : ∀ y : ℝ, μ ((fun x : ℝ ↦ (x, y)) ⁻¹' E) = 0 := fun y ↦ by
      have hpre : (fun x : ℝ ↦ (x, y)) ⁻¹' E = (fun x : ℝ ↦ x - y) ⁻¹' M₀ := rfl
      have hvol : volume ((fun x : ℝ ↦ x - y) ⁻¹' M₀) = 0 := by
        rw [(measurePreserving_sub_right volume y).measure_preimage
          (NullMeasurableSet.of_null hM₀_vol), hM₀_vol]
      rw [hpre]
      exact hμ hvol
    simp_rw [hzero, lintegral_zero]
  refine hf₀_meas.aestronglyMeasurable.congr ?_
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun p hp ↦ ?_) hE_prod
  change f₀ (p.1 - p.2) ≠ f (p.1 - p.2) at hp
  exact hM₀_sub hp.symm


end Papers.arxiv_2404_16542
