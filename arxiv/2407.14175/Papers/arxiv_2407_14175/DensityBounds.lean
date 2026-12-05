module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Gerstenberg, Ralph Neininger, Denis
   Spiegel, "On Policy Evaluation Algorithms in Distributional Reinforcement Learning",
   arXiv:2407.14175 (v1), https://arxiv.org/abs/2407.14175. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Density
public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2407_14175.MetricsContraction

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.Probability.Distributions.Affine

/-!
# Kolmogorov–Smirnov and Uniform Density-Approximation Bounds

This module formalizes Section 5 opening and Section 5.1 (`\label{sec:ks}`, `\label{sec:bounds}`)
of `arXiv:2407.14175v1`: the finite-difference density approximation `approxPdf`, Lipschitz CDF
bounds from bounded densities, Lemma 20 (`\label{lemma:ksbound}`, `\label{eq:ksbound}`), and
Corollary 21 (`\label{corrolary:ksbounds}`, `\label{eq:ksbound-sup}`, `\label{rej_bound}`).

## Main declarations

- `Papers.«arxiv-2407.14175».approxPdf`, `Papers.«arxiv-2407.14175».integral_approxPdf_eq_one`:
  finite-difference probability density $f_{\mu,\delta}$ and normalization.
- `Papers.«arxiv-2407.14175».holderWith_one_cdf_of_withDensity_le`,
  `Papers.«arxiv-2407.14175».holderWith_one_cdf_of_hasPDF_le`: Lipschitz CDF from bounded PDF.
- `Papers.«arxiv-2407.14175».ksEDist_le_of_holder_cdf`,
  `Papers.«arxiv-2407.14175».kolmogorovSmirnovDist_le_of_holder_cdf`,
  `Papers.«arxiv-2407.14175».ksEDist_le_of_bounded_pdf`: Lemma 20(a).
- `Papers.«arxiv-2407.14175».abs_approxPdf_sub_le_of_holder_pdf`,
  `Papers.«arxiv-2407.14175».sSup_abs_approxPdf_sub_le_of_holder_pdf`,
  `Papers.«arxiv-2407.14175».abs_approxPdf_sub_le_of_holder_bounded_pdf`: Lemma 20(b).
- `Papers.«arxiv-2407.14175».DistributionalMDP.stateSupDist_ksEDist_le_of_holder_cdf`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.stateSupDist_ksEDist_le_of_bounded_pdf`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.abs_approxPdf_sub_returnPdf_le`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.abs_approxPdf_sub_returnPdf_le_of_bounded_pdf`:
  Corollary 21(a)–(b).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.14175v1`), Section 5.1
(`\label{sec:ks}`, `\label{sec:bounds}`, `\label{lemma:ksbound}`, `\label{corrolary:ksbounds}`).

## Formalization notes

None for Section 5.1.
-/

public section
noncomputable section

open ENNReal (ofReal)
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2407_14175

/-! ### 1. Finite-Difference Density Approximation and Bounded-PDF Lipschitz CDFs -/

/-- Finite-difference PDF $f_{\mu,\delta}(x)$ (`\label{sec:ks}`). -/
def approxPdf (μ : ProbabilityMeasure ℝ) (δ : ℝ) (x : ℝ) : ℝ :=
  (cdf (μ : Measure ℝ) (x + δ) - cdf (μ : Measure ℝ) (x - δ)) / (2 * δ)
lemma approxPdf_def (μ : ProbabilityMeasure ℝ) (δ : ℝ) (x : ℝ) :
    approxPdf μ δ x = (cdf (μ : Measure ℝ) (x + δ) - cdf (μ : Measure ℝ) (x - δ)) / (2 * δ) := by
  unfold approxPdf; rfl
private lemma cdf_sub_cdf_eq_measureReal_Ioc (ν : Measure ℝ) [IsProbabilityMeasure ν] {a b : ℝ}
    (hab : a ≤ b) : cdf ν b - cdf ν a = ν.real (Ioc a b) := by
  rw [cdf_eq_real, cdf_eq_real, ← Iic_union_Ioc_eq_Iic hab,
    measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]; ring
/-- For $\delta > 0$, $f_{\mu, \delta}(x) \ge 0$ everywhere (`\label{sec:ks}`). -/
theorem approxPdf_nonneg (μ : ProbabilityMeasure ℝ) {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    0 ≤ approxPdf μ δ x :=
  div_nonneg (sub_nonneg.mpr (monotone_cdf ↑μ (by linarith))) (by positivity)
/-- Measurability of $f_{\mu, \delta}$. -/
theorem measurable_approxPdf (μ : ProbabilityMeasure ℝ) (δ : ℝ) : Measurable (approxPdf μ δ) :=
  (((monotone_cdf _).measurable.comp (measurable_id.add_const δ)).sub
    ((monotone_cdf _).measurable.comp (measurable_id.sub_const δ))).div_const (2 * δ)
/-- For $\delta > 0$, $\int f_{\mu, \delta}(x)\,dx = 1$ in `ℝ≥0∞` (`\label{sec:ks}`). -/
theorem lintegral_approxPdf_eq_one (μ : ProbabilityMeasure ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (∫⁻ x : ℝ, ofReal (approxPdf μ δ x)) = 1 := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 - δ < p.2 ∧ p.2 ≤ p.1 + δ}
  have hS_meas : MeasurableSet S := (measurableSet_lt (measurable_fst.sub_const δ)
    measurable_snd).inter (measurableSet_le measurable_snd (measurable_fst.add_const δ))
  have hslice_x (x : ℝ) : ofReal (cdf ↑μ (x + δ) - cdf ↑μ (x - δ)) =
      ∫⁻ y : ℝ, S.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, y) ∂↑μ := by
    rw [cdf_sub_cdf_eq_measureReal_Ioc ↑μ (by linarith), measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _), show (fun y : ℝ ↦ S.indicator
        (1 : ℝ × ℝ → ℝ≥0∞) (x, y)) = (Ioc (x - δ) (x + δ)).indicator 1 by ext y; rfl,
      lintegral_indicator_one measurableSet_Ioc]
  have hslice_y (y : ℝ) : (∫⁻ x : ℝ, S.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, y)) = ofReal (2 * δ) := by
    have hiff (x : ℝ) : (x, y) ∈ S ↔ x ∈ Ico (y - δ) (y + δ) :=
      ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rw [show (fun x : ℝ ↦ S.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, y)) = (Ico (y - δ) (y + δ)).indicator 1
      by ext x; simp only [indicator, Pi.one_apply, hiff x],
      lintegral_indicator_one measurableSet_Ico, Real.volume_Ico]; ring_nf
  have hpt (x : ℝ) : ofReal (approxPdf μ δ x) =
      ofReal ((2 * δ)⁻¹) * ofReal (cdf ↑μ (x + δ) - cdf ↑μ (x - δ)) := by
    rw [approxPdf_def, div_eq_inv_mul, ENNReal.ofReal_mul (by positivity)]
  simp_rw [hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hslice_x]
  rw [lintegral_lintegral_swap (f := fun x y ↦ S.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, y))
    (measurable_const.indicator hS_meas).aemeasurable]; simp_rw [hslice_y]
  rw [lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
/-- For $\delta > 0$, $f_{\mu, \delta}$ is Lebesgue integrable (`\label{sec:ks}`). -/
theorem integrable_approxPdf (μ : ProbabilityMeasure ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (approxPdf μ δ) volume :=
  ⟨(measurable_approxPdf μ δ).aestronglyMeasurable, by
    simp_rw [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (approxPdf_nonneg μ hδ _)]
    exact (lintegral_approxPdf_eq_one μ hδ).symm ▸ ENNReal.one_lt_top⟩
/-- For $\delta > 0$, $\int_{-\infty}^\infty f_{\mu, \delta}(x)\,dx = 1$ (`\label{sec:ks}`). -/
theorem integral_approxPdf_eq_one (μ : ProbabilityMeasure ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∫ x : ℝ, approxPdf μ δ x = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall (approxPdf_nonneg μ hδ))
    (measurable_approxPdf μ δ).aestronglyMeasurable, lintegral_approxPdf_eq_one μ hδ,
    ENNReal.toReal_one]
/-- Real-valued characterization of `HolderWith C r f` on `ℝ → ℝ`. -/
theorem holderWith_iff_abs_sub_le {C r : ℝ≥0} {f : ℝ → ℝ} :
    HolderWith C r f ↔ ∀ x y : ℝ, |f x - f y| ≤ (C : ℝ) * |x - y| ^ (r : ℝ) := by
  refine ⟨fun h x y ↦ by simpa [Real.dist_eq] using h.dist_le x y, fun h x y ↦ ?_⟩
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ENNReal.coe_nnreal_eq,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) r.coe_nonneg, ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x y)
/-- Density $f_\nu \le M$ a.e. implies $M$-Lipschitz $F_\nu$ (`\label{sec:bounds}`). -/
theorem holderWith_one_cdf_of_withDensity_le {ν : ProbabilityMeasure ℝ} {f : ℝ → ℝ} {M : ℝ≥0} (hν
    : (ν : Measure ℝ) = volume.withDensity (fun x ↦ ofReal (f x))) (hf_le : ∀ᵐ x ∂volume, f x ≤ M)
    : HolderWith M 1 (cdf (ν : Measure ℝ)) := by
  rw [holderWith_iff_abs_sub_le]; intro x y; simp only [NNReal.coe_one, Real.rpow_one]
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]; exact this y x (le_of_not_ge hxy)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (monotone_cdf _ hxy)),
    cdf_sub_cdf_eq_measureReal_Ioc ↑ν hxy, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
  have hmeas_le : (ν : Measure ℝ) (Ioc x y) ≤ ofReal ((M : ℝ) * (y - x)) := by
    rw [hν, withDensity_apply _ measurableSet_Ioc]; exact (lintegral_mono_ae
      ((ae_restrict_of_ae hf_le).mono fun t ht ↦ ENNReal.coe_nnreal_eq M ▸
        ENNReal.ofReal_le_ofReal ht)).trans_eq (by rw [lintegral_const,
      Measure.restrict_apply_univ, Real.volume_Ioc, ENNReal.coe_nnreal_eq,
      ← ENNReal.ofReal_mul M.coe_nonneg])
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
  rwa [← measureReal_def, ENNReal.toReal_ofReal (mul_nonneg M.coe_nonneg (sub_nonneg.mpr hxy))]
    at hreal
/-- `HasPDF` specialization of `holderWith_one_cdf_of_withDensity_le` (`\label{sec:bounds}`). -/
theorem holderWith_one_cdf_of_hasPDF_le (ν : ProbabilityMeasure ℝ) {M : ℝ≥0} [HasPDF (id : ℝ → ℝ)
    (ν : Measure ℝ) volume] (hf_le : ∀ᵐ x ∂volume, (pdf (id : ℝ → ℝ) (ν : Measure ℝ) volume
    x).toReal ≤ M) : HolderWith M 1 (cdf (ν : Measure ℝ)) := by
  have hmap := map_eq_withDensity_pdf (id : ℝ → ℝ) ↑ν volume; rw [Measure.map_id] at hmap
  have hfin : ∀ᵐ x ∂volume, pdf (id : ℝ → ℝ) ↑ν volume x < ∞ := ae_lt_top
    (measurable_pdf (id : ℝ → ℝ) ↑ν volume)
    (by rw [pdf.lintegral_eq_measure_univ, measure_univ]; exact ENNReal.one_ne_top)
  refine holderWith_one_cdf_of_withDensity_le ?_ hf_le; conv_lhs => rw [hmap]
  exact withDensity_congr_ae (hfin.mono fun _ hx ↦ (ENNReal.ofReal_toReal hx.ne).symm)

/-! ### 2. Uniform Bounds Between KS, Wasserstein, and Density Approximations (Lemma 20) -/

/-- Lemma 20(a) (`\label{lemma:ksbound}`): KS bound via $w_\beta$ for $\varrho$-Hölder $F_\nu$. -/
theorem ksEDist_le_of_holder_cdf (μ ν : ProbabilityMeasure ℝ) {M ϱ β : ℝ}
    (hM : 0 < M) (hϱ : 0 < ϱ) (hβ : 0 < β)
    (hF : ∀ x y : ℝ, |cdf (ν : Measure ℝ) x - cdf (ν : Measure ℝ) y| ≤ M * |x - y| ^ ϱ) :
    let a := ϱ / (ϱ + β)
    ksEDist μ ν ≤ ofReal (a ^ (-a) * M ^ (1 - a)) * wOT β μ ν ^ (a * max 1 β) := by
  intro a; have hϱβ : 0 < ϱ + β := add_pos hϱ hβ; have ha_pos : 0 < a := div_pos hϱ hϱβ
  have h1a : 1 - a = β / (ϱ + β) := by
    change 1 - ϱ / (ϱ + β) = β / (ϱ + β); have := hϱβ.ne'; field_simp; ring
  have hconst_pos : 0 < a ^ (-a) * M ^ (1 - a) := mul_pos (Real.rpow_pos_of_pos ha_pos _)
    (Real.rpow_pos_of_pos hM _); have hm_pos : (0 : ℝ) < max 1 β := lt_max_of_lt_right hβ
  by_cases hw_top : wOT β μ ν = ∞
  · rw [hw_top, ENNReal.top_rpow_of_pos (mul_pos ha_pos hm_pos),
      ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hconst_pos)]; exact le_top
  obtain ⟨π, hπ⟩ := TauCeti.exists_isOptimalCoupling_edist_rpow (μ : Measure ℝ) (ν : Measure ℝ) β
  have hcost_eq : ∫⁻ z : ℝ × ℝ, edist z.1 z.2 ^ β ∂π = wOT β μ ν ^ max (1 : ℝ) β :=
    hπ.lintegral_eq.trans (wOT_rpow_max_eq_transportCost hβ μ ν).symm
  have hT_ne_top : (wOT β μ ν ^ max (1 : ℝ) β) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hm_pos.le hw_top
  let W : ℝ := (wOT β μ ν ^ max (1 : ℝ) β).toReal; have hW_nn : 0 ≤ W := ENNReal.toReal_nonneg
  have hW_ofReal : ofReal (W ^ a) = wOT β μ ν ^ (a * max 1 β) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hW_nn ha_pos.le, ENNReal.ofReal_toReal hT_ne_top,
      ← ENNReal.rpow_mul, mul_comm]
  rw [ksEDist_def, ← hW_ofReal, ← ENNReal.ofReal_mul hconst_pos.le]
  refine ENNReal.ofReal_le_ofReal (kolmogorovSmirnovDist_le_iff.mpr fun x ↦ ?_)
  let d : ℝ := |cdf ↑μ x - cdf ↑ν x|
  rcases (abs_nonneg (cdf ↑μ x - cdf ↑ν x)).eq_or_lt with hd0 | hd_pos
  · rw [← hd0]; positivity
  change d ≤ a ^ (-a) * M ^ (1 - a) * W ^ a
  have htail_lb (t : ℝ) (ht : 0 < t) :
      ofReal (d - M * t ^ ϱ) ≤ π {z : ℝ × ℝ | t < |z.1 - z.2|} := by
    have hprob_π : IsProbabilityMeasure π := hπ.toIsCoupling.isProbabilityMeasure
    have h1_eq : π.real {z : ℝ × ℝ | z.1 ≤ x} = cdf ↑μ x := by
      rw [cdf_eq_real, ← hπ.toIsCoupling.fst_eq, Measure.fst, measureReal_def, measureReal_def,
        Measure.map_apply measurable_fst measurableSet_Iic]; rfl
    have h2_eq (y : ℝ) : π.real {z : ℝ × ℝ | z.2 ≤ y} = cdf ↑ν y := by
      rw [cdf_eq_real, ← hπ.toIsCoupling.snd_eq, Measure.snd, measureReal_def, measureReal_def,
        Measure.map_apply measurable_snd measurableSet_Iic]; rfl
    suffices hreal_lb : d - M * t ^ ϱ ≤ π.real {z : ℝ × ℝ | t < |z.1 - z.2|} by
      rw [measureReal_def] at hreal_lb; exact (ENNReal.ofReal_le_ofReal hreal_lb).trans_eq
        (ENNReal.ofReal_toReal (measure_ne_top _ _))
    have hstep (A B : Set (ℝ × ℝ)) (hsub : A ⊆ B ∪ {z : ℝ × ℝ | t < |z.1 - z.2|}) :
        π.real A - π.real B ≤ π.real {z : ℝ × ℝ | t < |z.1 - z.2|} := by
      linarith [(measureReal_mono (μ := π) hsub).trans (measureReal_union_le _ _)]
    rcases le_total (cdf ↑ν x) (cdf ↑μ x) with hle | hle
    · have := hstep {z | z.1 ≤ x} {z | z.2 ≤ x + t} fun z hz ↦ if hz2 : z.2 ≤ x + t then
        Or.inl hz2 else Or.inr ((by linarith [mem_ofPred.mp hz, not_le.mp hz2] : t < z.2 -
          z.1).trans_le ((le_abs_self _).trans_eq (abs_sub_comm _ _)))
      have hhold := hF (x + t) x; rw [add_sub_cancel_left, abs_of_pos ht] at hhold
      have hd_eq : d = cdf ↑μ x - cdf ↑ν x := abs_of_nonneg (sub_nonneg.mpr hle)
      rw [h1_eq, h2_eq (x + t)] at this; linarith [le_abs_self (cdf ↑ν (x + t) - cdf ↑ν x)]
    · have := hstep {z | z.2 ≤ x - t} {z | z.1 ≤ x} fun z hz ↦ if hz1 : z.1 ≤ x then Or.inl hz1
        else Or.inr ((by linarith [mem_ofPred.mp hz, not_le.mp hz1] : t < z.1 - z.2).trans_le
          (le_abs_self _))
      have hhold := hF x (x - t); rw [sub_sub_cancel, abs_of_pos ht] at hhold
      rw [h1_eq, h2_eq (x - t)] at this
      rw [show d = cdf ↑ν x - cdf ↑μ x from (abs_sub_comm _ _).trans (abs_of_nonneg
        (sub_nonneg.mpr hle))]
      linarith [le_abs_self (cdf ↑ν x - cdf ↑ν (x - t))]
  let t₀ : ℝ := (d / M) ^ (1 / ϱ)
  have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos (div_pos hd_pos hM) _
  have ht₀_pow : M * t₀ ^ ϱ = d := by
    dsimp [t₀]; rw [← Real.rpow_mul (div_nonneg hd_pos.le hM.le), one_div_mul_cancel hϱ.ne',
      Real.rpow_one, mul_div_cancel₀ _ hM.ne']
  have hlayer : ofReal β * ∫⁻ t in Ioc 0 t₀, π {z : ℝ × ℝ | t < |z.1 - z.2|} * ofReal (t ^ (β -
      1)) ≤ ∫⁻ z : ℝ × ℝ, edist z.1 z.2 ^ β ∂π := by
    have hedist_eq : (∫⁻ z : ℝ × ℝ, edist z.1 z.2 ^ β ∂π) =
        ∫⁻ z : ℝ × ℝ, ofReal (|z.1 - z.2| ^ β) ∂π := lintegral_congr fun z ↦ by
      rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hβ.le]
    rw [hedist_eq, lintegral_rpow_eq_lintegral_meas_lt_mul π (f := fun z : ℝ × ℝ ↦ |z.1 - z.2|)
      (.of_forall fun _ ↦ abs_nonneg _) ((continuous_abs.measurable.comp (measurable_fst.sub
      measurable_snd)).aemeasurable) hβ]
    exact mul_le_mul_right (lintegral_mono_set Ioc_subset_Ioi_self) _
  let hfn : ℝ → ℝ := fun t ↦ β * d * t ^ (β - 1) - β * M * t ^ (ϱ + β - 1)
  have hfn_eq (t : ℝ) (ht : t ∈ Ioc 0 t₀) : hfn t = β * ((d - M * t ^ ϱ) * t ^ (β - 1)) := by
    dsimp [hfn]; rw [show t ^ (ϱ + β - 1) = t ^ ϱ * t ^ (β - 1) by
      rw [← Real.rpow_add ht.1]; congr 1; ring]; ring
  have hfn_nn (t : ℝ) (ht : t ∈ Ioc 0 t₀) : 0 ≤ hfn t := by
    rw [hfn_eq t ht]; exact mul_nonneg hβ.le (mul_nonneg (sub_nonneg.mpr
      (ht₀_pow ▸ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1.le ht.2 hϱ.le) hM.le))
      (Real.rpow_nonneg ht.1.le _))
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (β - 1)) volume 0 t₀ :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (ϱ + β - 1)) volume 0 t₀ :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hval : ∫ t in (0)..t₀, hfn t = a * d * t₀ ^ β := by
    dsimp [hfn]; rw [intervalIntegral.integral_sub (hint1.const_mul _) (hint2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith)),
      sub_add_cancel, sub_add_cancel, Real.zero_rpow hβ.ne', Real.zero_rpow hϱβ.ne',
      sub_zero, sub_zero, Real.rpow_add ht₀_pos ϱ β,
      show β * d * (t₀ ^ β / β) = d * t₀ ^ β by
        rw [mul_comm β d, mul_assoc, mul_div_cancel₀ _ hβ.ne'],
      show β * M * (t₀ ^ ϱ * t₀ ^ β / (ϱ + β)) = (1 - a) * d * t₀ ^ β by
        rw [← mul_div_assoc, ← mul_assoc (β * M), mul_assoc β M, ht₀_pow, h1a]; ring]
    ring
  have hint_on : IntegrableOn hfn (Ioc 0 t₀) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀_pos.le).mp
      ((hint1.const_mul (β * d)).sub (hint2.const_mul (β * M)))
  have hofReal_le : ofReal (a * d * t₀ ^ β) ≤ ofReal W := by
    rw [ENNReal.ofReal_toReal hT_ne_top, ← hcost_eq, ← hval,
      intervalIntegral.integral_of_le ht₀_pos.le,
      ofReal_integral_eq_lintegral_ofReal hint_on ((ae_restrict_mem measurableSet_Ioc).mono hfn_nn)]
    refine (?_ : (∫⁻ t in Ioc 0 t₀, ofReal (hfn t)) ≤ _).trans hlayer
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_)
    rw [hfn_eq t ht, ENNReal.ofReal_mul hβ.le, ENNReal.ofReal_mul' (Real.rpow_nonneg ht.1.le _)]
    exact mul_le_mul_right (mul_le_mul_left (htail_lb t ht.1) _) _
  have hrpow_W : (a * d * t₀ ^ β) ^ a ≤ W ^ a :=
    Real.rpow_le_rpow (by positivity) ((ENNReal.ofReal_le_ofReal_iff hW_nn).mp hofReal_le) ha_pos.le
  have hlhs_simp : a ^ (-a) * M ^ (1 - a) * (a * d * t₀ ^ β) ^ a = d := by
    have ht₀_rpow : (t₀ ^ β) ^ a = (d / M) ^ (1 - a) := by
      dsimp [t₀]; rw [← Real.rpow_mul (div_nonneg hd_pos.le hM.le),
        ← Real.rpow_mul (div_nonneg hd_pos.le hM.le)]; congr 1
      rw [h1a]; dsimp [a]; have := hϱ.ne'; have := hϱβ.ne'; field_simp
    rw [Real.mul_rpow (mul_nonneg ha_pos.le hd_pos.le) (Real.rpow_nonneg ht₀_pos.le _),
      Real.mul_rpow ha_pos.le hd_pos.le, ht₀_rpow, Real.div_rpow hd_pos.le hM.le,
      show a ^ (-a) * M ^ (1 - a) * (a ^ a * d ^ a * (d ^ (1 - a) / M ^ (1 - a))) =
        (a ^ (-a) * a ^ a) * (M ^ (1 - a) * (d ^ (1 - a) / M ^ (1 - a))) * d ^ a by ring,
      show a ^ (-a) * a ^ a = 1 by rw [← Real.rpow_add ha_pos, neg_add_cancel, Real.rpow_zero],
      mul_div_cancel₀ _ (Real.rpow_pos_of_pos hM _).ne', one_mul, mul_comm,
      ← Real.rpow_add hd_pos, add_sub_cancel, Real.rpow_one]
  exact hlhs_simp ▸ mul_le_mul_of_nonneg_left hrpow_W hconst_pos.le
/-- Lemma 20(a) (`\label{lemma:ksbound}`): KS bound via $w_\beta$ for $\varrho$-Hölder $F_\nu$. -/
theorem kolmogorovSmirnovDist_le_of_holder_cdf (μ ν : ProbabilityMeasure ℝ) {M ϱ β : ℝ}
    (hM : 0 < M) (hϱ : 0 < ϱ) (hβ : 0 < β) (hw : wOT β μ ν ≠ ∞)
    (hF : ∀ x y : ℝ, |cdf (ν : Measure ℝ) x - cdf (ν : Measure ℝ) y| ≤ M * |x - y| ^ ϱ) :
    let a := ϱ / (ϱ + β); kolmogorovSmirnovDist (μ : Measure ℝ) (ν : Measure ℝ) ≤ a ^ (-a) * M ^
        (1 - a) * (wOT β μ ν).toReal ^ (a * max 1 β) := by
  intro a; have ha_pos : 0 < a := div_pos hϱ (add_pos hϱ hβ)
  have hconst_nn : 0 ≤ a ^ (-a) * M ^ (1 - a) := by positivity
  have hbound := ksEDist_le_of_holder_cdf μ ν hM hϱ hβ hF; dsimp only at hbound
  rw [ksEDist_def, ← ENNReal.ofReal_toReal hw, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
    (mul_pos ha_pos (lt_max_of_lt_right hβ)).le, ← ENNReal.ofReal_mul hconst_nn] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbound
/-- For any probability measure $\nu$, a $\varrho$-Hölder constant $M$ of $F_\nu$ is positive. -/
theorem pos_of_holderWith_cdf (ν : ProbabilityMeasure ℝ) {M ϱ : ℝ≥0} (hF : HolderWith M ϱ (cdf (ν
    : Measure ℝ))) : 0 < M := by
  refine pos_iff_ne_zero.mpr fun hM0 ↦ ?_; subst hM0
  have hc0 : (cdf ↑ν : ℝ → ℝ) = fun _ ↦ cdf ↑ν 0 := funext fun x ↦ holderWith_zero_iff.mp hF x 0
  have hbot := tendsto_cdf_atBot ↑ν; have htop := tendsto_cdf_atTop ↑ν
  rw [hc0] at hbot htop; linarith [tendsto_nhds_unique tendsto_const_nhds hbot,
    tendsto_nhds_unique tendsto_const_nhds htop]
/-- Lemma 20(a) (`\label{lemma:ksbound}`): KS bound via $w_\beta$ for $\varrho$-Hölder $F_\nu$. -/
theorem ksEDist_le_of_holderWith_cdf (μ ν : ProbabilityMeasure ℝ) {M ϱ : ℝ≥0} {β : ℝ} (hϱ : 0 < ϱ)
  (hβ : 0 < β) (hF : HolderWith M ϱ (cdf (ν : Measure ℝ))) : let a := (ϱ : ℝ) / ((ϱ : ℝ) + β)
  ksEDist μ ν ≤ ofReal (a ^ (-a) * (M : ℝ) ^ (1 - a)) * wOT β μ ν ^ (a * max 1 β) :=
  ksEDist_le_of_holder_cdf μ ν (NNReal.coe_pos.mpr (pos_of_holderWith_cdf ν hF))
  (NNReal.coe_pos.mpr hϱ) hβ (holderWith_iff_abs_sub_le.mp hF)
/-- Lemma 20(a) (`\label{lemma:ksbound}`): KS bound via $w_\beta$ for $\varrho$-Hölder $F_\nu$. -/
theorem ksEDist_le_of_bounded_pdf (μ ν : ProbabilityMeasure ℝ) {f : ℝ → ℝ} {M β : ℝ} (hM : 0 < M)
  (hβ : 0 < β) (hν : (ν : Measure ℝ) = volume.withDensity (fun x ↦ ofReal (f x))) (hf_le : ∀ᵐ x
  ∂volume, f x ≤ M) : let a := 1 / (1 + β); ksEDist μ ν ≤ ofReal (a ^ (-a) * M ^ (1 - a)) * wOT β
  μ ν ^ (a * max 1 β) := ksEDist_le_of_holder_cdf μ ν hM zero_lt_one hβ
  (holderWith_iff_abs_sub_le.mp (holderWith_one_cdf_of_withDensity_le (M := ⟨M, hM.le⟩) hν hf_le))
private lemma continuous_of_holder_real {f : ℝ → ℝ} {C τ : ℝ} (hτ : 0 < τ)
    (hf : ∀ x y : ℝ, |f x - f y| ≤ C * |x - y| ^ τ) : Continuous f :=
  (HolderWith.continuous (C := ⟨max C 0, le_max_right C 0⟩) (r := ⟨τ, hτ.le⟩)
    (holderWith_iff_abs_sub_le.mpr fun x y ↦ (hf x y).trans (mul_le_mul_of_nonneg_right
      (le_max_left C 0) (Real.rpow_nonneg (abs_nonneg _) _)))) (NNReal.coe_pos.mp hτ)
/-- Lemma 20(b) (`\label{lemma:ksbound}`): $|f_{\mu,\delta}(x)-f_\nu(x)| \le
\delta^{-1}\mathrm{ks}+C\delta^\tau$. -/
theorem abs_approxPdf_sub_le_of_holder_pdf (μ ν : ProbabilityMeasure ℝ) {f : ℝ → ℝ} {C τ δ : ℝ}
    (hC : 0 ≤ C) (hτ : 0 < τ) (hδ : 0 < δ) (hf_nn : ∀ x : ℝ, 0 ≤ f x) (hν : (ν : Measure ℝ) =
    volume.withDensity (fun x ↦ ofReal (f x))) (hf_hold : ∀ x y : ℝ, |f x - f y| ≤ C * |x - y| ^
    τ) (x : ℝ) : |approxPdf μ δ x - f x| ≤ (1 / δ) * kolmogorovSmirnovDist (μ : Measure ℝ) (ν :
    Measure ℝ) + C * δ ^ τ := by
  have hf_int : Integrable f volume := TauCeti.Probability.integrable_of_eq_withDensity hν
    (continuous_of_holder_real hτ hf_hold).measurable.aemeasurable (.of_forall hf_nn)
  have h1 : |approxPdf μ δ x - approxPdf ν δ x| ≤ (1 / δ) * kolmogorovSmirnovDist ↑μ ↑ν := by
    rw [approxPdf_def, approxPdf_def, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * δ)]
    have hnum : |(cdf ↑μ (x + δ) - cdf ↑μ (x - δ)) - (cdf ↑ν (x + δ) - cdf ↑ν (x - δ))| ≤
        2 * kolmogorovSmirnovDist ↑μ ↑ν := by
      rw [show (cdf ↑μ (x + δ) - cdf ↑μ (x - δ)) - (cdf ↑ν (x + δ) - cdf ↑ν (x - δ)) =
        (cdf ↑μ (x + δ) - cdf ↑ν (x + δ)) - (cdf ↑μ (x - δ) - cdf ↑ν (x - δ)) by ring]
      exact (abs_sub _ _).trans ((add_le_add (abs_cdf_sub_le_kolmogorovSmirnovDist _ _ _)
        (abs_cdf_sub_le_kolmogorovSmirnovDist _ _ _)).trans_eq (by ring))
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by field_simp)
  have h2 : |approxPdf ν δ x - f x| ≤ C * δ ^ τ := by
    have hcdf_diff : cdf ↑ν (x + δ) - cdf ↑ν (x - δ) = ∫ y in Ioc (x - δ) (x + δ), f y := by
      rw [cdf_sub_cdf_eq_measureReal_Ioc ↑ν (by linarith), hν]
      exact TauCeti.Probability.measureReal_withDensity_ofReal (.of_forall hf_nn)
        measurableSet_Ioc (continuous_of_holder_real hτ hf_hold).measurable.aemeasurable
    have hvol_Ioc : volume.real (Ioc (x - δ) (x + δ)) = 2 * δ := by
      rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]; ring
    have hsub_int : approxPdf ν δ x - f x =
        (∫ y in Ioc (x - δ) (x + δ), (f y - f x)) / (2 * δ) := by
      rw [approxPdf_def, hcdf_diff, integral_sub hf_int.integrableOn
        (integrableOn_const (by simp [Real.volume_Ioc])), setIntegral_const, smul_eq_mul, hvol_Ioc]
      field_simp
    rw [hsub_int, abs_div, abs_of_pos (by positivity : 0 < 2 * δ)]
    have hint_diff : IntegrableOn (fun y : ℝ ↦ f y - f x) (Ioc (x - δ) (x + δ)) volume :=
      hf_int.integrableOn.sub (integrableOn_const (by simp [Real.volume_Ioc]))
    have hnorm_le : |∫ y in Ioc (x - δ) (x + δ), (f y - f x)| ≤ (2 * δ) * (C * δ ^ τ) := by
      rw [← Real.norm_eq_abs]; refine (norm_integral_le_integral_norm _).trans
        ((setIntegral_mono_on (g := fun _ ↦ C * δ ^ τ) hint_diff.norm (integrableOn_const
          (by simp [Real.volume_Ioc])) measurableSet_Ioc fun y hy ↦ ?_).trans_eq
          (by rw [setIntegral_const, smul_eq_mul, hvol_Ioc]))
      rw [Real.norm_eq_abs]; exact (hf_hold y x).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) (abs_sub_le_iff.mpr
          ⟨by linarith [hy.2], by linarith [hy.1]⟩) hτ.le) hC)
    exact (div_le_div_of_nonneg_right hnorm_le (by positivity)).trans_eq
      (mul_div_cancel_left₀ _ (by positivity))
  exact (abs_sub_le (approxPdf μ δ x) (approxPdf ν δ x) (f x)).trans (add_le_add h1 h2)
/-- Lemma 20(b) (`\label{lemma:ksbound}`): $|f_{\mu,\delta}(x)-f_\nu(x)| \le
\delta^{-1}\mathrm{ks}+C\delta^\tau$. -/
theorem bddAbove_range_abs_approxPdf_sub_of_holder_pdf (μ ν : ProbabilityMeasure ℝ)
    {f : ℝ → ℝ} {C τ δ : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ) (hδ : 0 < δ) (hf_nn : ∀ x : ℝ, 0 ≤ f x)
    (hν : (ν : Measure ℝ) = volume.withDensity (fun x ↦ ofReal (f x)))
    (hf_hold : ∀ x y : ℝ, |f x - f y| ≤ C * |x - y| ^ τ) :
    BddAbove (Set.range fun x : ℝ ↦ |approxPdf μ δ x - f x|) :=
  ⟨(1 / δ) * kolmogorovSmirnovDist ↑μ ↑ν + C * δ ^ τ,
    by rintro _ ⟨x, rfl⟩; exact abs_approxPdf_sub_le_of_holder_pdf μ ν hC hτ hδ hf_nn hν hf_hold x⟩
/-- Lemma 20(b) (`\label{lemma:ksbound}`): $|f_{\mu,\delta}(x)-f_\nu(x)| \le
\delta^{-1}\mathrm{ks}+C\delta^\tau$. -/
theorem sSup_abs_approxPdf_sub_le_of_holder_pdf (μ ν : ProbabilityMeasure ℝ) {f : ℝ → ℝ} {C τ δ :
    ℝ} (hC : 0 ≤ C) (hτ : 0 < τ) (hδ : 0 < δ) (hf_nn : ∀ x : ℝ, 0 ≤ f x) (hν : (ν : Measure ℝ) =
    volume.withDensity (fun x ↦ ofReal (f x))) (hf_hold : ∀ x y : ℝ, |f x - f y| ≤ C * |x - y| ^
    τ) : sSup (Set.range fun x : ℝ ↦ |approxPdf μ δ x - f x|) ≤ (1 / δ) * kolmogorovSmirnovDist (μ
    : Measure ℝ) (ν : Measure ℝ) + C * δ ^ τ :=
  csSup_le (Set.range_nonempty _) (fun _ ⟨x, hx⟩ ↦
    hx ▸ abs_approxPdf_sub_le_of_holder_pdf μ ν hC hτ hδ hf_nn hν hf_hold x)
/-- Lemma 20(b) (`\label{lemma:ksbound}`): $|f_{\mu,\delta}(x)-f_\nu(x)| \le
\delta^{-1}\mathrm{ks}+C\delta^\tau$. -/
theorem abs_approxPdf_sub_le_of_holder_bounded_pdf (μ ν : ProbabilityMeasure ℝ)
    {f : ℝ → ℝ} {C τ M β δ : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ) (hM : 0 < M) (hβ : 0 < β)
    (hδ : 0 < δ) (hw : wOT β μ ν ≠ ∞) (hf_nn : ∀ x : ℝ, 0 ≤ f x) (hf_le : ∀ x : ℝ, f x ≤ M)
    (hν : (ν : Measure ℝ) = volume.withDensity (fun x ↦ ofReal (f x)))
    (hf_hold : ∀ x y : ℝ, |f x - f y| ≤ C * |x - y| ^ τ) (x : ℝ) : let a := 1 / (1 + β)
    |approxPdf μ δ x - f x| ≤
      (1 / δ) * (a ^ (-a) * M ^ (1 - a) * (wOT β μ ν).toReal ^ (a * max 1 β)) + C * δ ^ τ := by
  intro a; have hks := kolmogorovSmirnovDist_le_of_holder_cdf μ ν hM zero_lt_one hβ hw
    (holderWith_iff_abs_sub_le.mp (holderWith_one_cdf_of_withDensity_le (M := ⟨M, hM.le⟩) hν
    (.of_forall hf_le))); exact (abs_approxPdf_sub_le_of_holder_pdf μ ν hC hτ hδ hf_nn hν hf_hold
    x).trans (add_le_add (mul_le_mul_of_nonneg_left hks (by positivity)) le_rfl)

/-! ### 3. State-Supremum KS and Density Approximation Bounds for MDPs (Corollary 21) -/

/-- For any two state-indexed distribution families, `stateSupDist ksEDist η η' ≤ 1`. -/
theorem stateSupDist_ksEDist_le_one {S : Type*} [Fintype S] (η η' : S → ProbabilityMeasure ℝ) :
    stateSupDist ksEDist η η' ≤ 1 := by
  rw [stateSupDist_le_iff]; intro s; rw [ksEDist_def, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (kolmogorovSmirnovDist_le_one _ _)
namespace DistributionalMDP
section KsBounds
variable {S A : Type*} [Fintype S] [Fintype A] (mdp : DistributionalMDP S A)
/-- Corollary 21(a) (`\label{corrolary:ksbounds}`): uniform state-supremum KS bound. -/
theorem stateSupDist_ksEDist_le_of_holder_cdf (η : S → ProbabilityMeasure ℝ) {M ϱ β : ℝ}
    (hM : 0 < M) (hϱ : 0 < ϱ) (hβ : 0 < β)
    (hF : ∀ (s : S) (x y : ℝ), |cdf (mdp.returnDist s : Measure ℝ) x -
      cdf (mdp.returnDist s : Measure ℝ) y| ≤ M * |x - y| ^ ϱ) : let a := ϱ / (ϱ + β)
    stateSupDist ksEDist η mdp.returnDist ≤ ofReal (a ^ (-a) * M ^ (1 - a)) *
      stateSupDist (wOT β) η mdp.returnDist ^ (a * max 1 β) := by
  intro a; have ha_pos : 0 < a := div_pos hϱ (add_pos hϱ hβ)
  have hm_pos : (0 : ℝ) < max 1 β := lt_max_of_lt_right hβ; rw [stateSupDist_le_iff]; intro s
  refine (ksEDist_le_of_holder_cdf (η s) (mdp.returnDist s) hM hϱ hβ (hF s)).trans ?_
  gcongr; exact le_stateSupDist (wOT β) η mdp.returnDist s
/-- Corollary 21(a) (`\label{corrolary:ksbounds}`): uniform state-supremum KS bound. -/
theorem stateSupDist_ksEDist_le_of_bounded_pdf (η : S → ProbabilityMeasure ℝ) {fStar : S → ℝ → ℝ}
  {M β : ℝ} (hM : 0 < M) (hβ : 0 < β) (hpdf : ∀ s : S, (mdp.returnDist s : Measure ℝ) =
  volume.withDensity (fun x ↦ ofReal (fStar s x))) (hf_le : ∀ s : S, ∀ᵐ x ∂volume, fStar s x ≤ M)
  : let a := 1 / (1 + β); stateSupDist ksEDist η mdp.returnDist ≤ ofReal (a ^ (-a) * M ^ (1 - a))
  * stateSupDist (wOT β) η mdp.returnDist ^ (a * max 1 β) :=
  mdp.stateSupDist_ksEDist_le_of_holder_cdf η hM zero_lt_one hβ fun s ↦
  holderWith_iff_abs_sub_le.mp (holderWith_one_cdf_of_withDensity_le (M := ⟨M, hM.le⟩) (hpdf s)
  (hf_le s))
/-- Corollary 21(b) (`\label{corrolary:ksbounds}`): uniform state-supremum PDF error bound. -/
theorem abs_approxPdf_sub_returnPdf_le (η : S → ProbabilityMeasure ℝ) {fStar : S → ℝ → ℝ} {C τ δ :
    ℝ} (hC : 0 ≤ C) (hτ : 0 < τ) (hδ : 0 < δ) (hf_nn : ∀ (s : S) (x : ℝ), 0 ≤ fStar s x) (hpdf : ∀
    s : S, (mdp.returnDist s : Measure ℝ) = volume.withDensity (fun x ↦ ofReal (fStar s x)))
    (hf_hold : ∀ (s : S) (x y : ℝ), |fStar s x - fStar s y| ≤ C * |x - y| ^ τ) (s : S) (x : ℝ) :
    |approxPdf (η s) δ x - fStar s x| ≤ (1 / δ) * (stateSupDist ksEDist η mdp.returnDist).toReal +
    C * δ ^ τ := by
  have hks_le : kolmogorovSmirnovDist ↑(η s) ↑(mdp.returnDist s) ≤
      (stateSupDist ksEDist η mdp.returnDist).toReal := by
    have hsup_ne_top : stateSupDist ksEDist η mdp.returnDist ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (stateSupDist_ksEDist_le_one η mdp.returnDist)
    have hle := le_stateSupDist ksEDist η mdp.returnDist s; rw [ksEDist_def] at hle
    have htr := ENNReal.toReal_mono hsup_ne_top hle
    rwa [ENNReal.toReal_ofReal (kolmogorovSmirnovDist_nonneg _ _)] at htr
  exact (abs_approxPdf_sub_le_of_holder_pdf (η s) (mdp.returnDist s) hC hτ hδ (hf_nn s) (hpdf s)
    (hf_hold s) x).trans (add_le_add (mul_le_mul_of_nonneg_left hks_le (by positivity)) le_rfl)
/-- Corollary 21(b) (`\label{corrolary:ksbounds}`): uniform state-supremum PDF error bound. -/
theorem abs_approxPdf_sub_returnPdf_le_of_bounded_pdf (η : S → ProbabilityMeasure ℝ)
    {fStar : S → ℝ → ℝ} {C τ M β δ : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ) (hM : 0 < M) (hβ : 0 < β)
    (hδ : 0 < δ) (hw : stateSupDist (wOT β) η mdp.returnDist ≠ ∞)
    (hf_nn : ∀ (s : S) (x : ℝ), 0 ≤ fStar s x) (hf_le : ∀ (s : S) (x : ℝ), fStar s x ≤ M)
    (hpdf : ∀ s : S, (mdp.returnDist s : Measure ℝ) =
      volume.withDensity (fun x ↦ ofReal (fStar s x)))
    (hf_hold : ∀ (s : S) (x y : ℝ), |fStar s x - fStar s y| ≤ C * |x - y| ^ τ) (s : S) (x : ℝ) :
    let a := 1 / (1 + β); |approxPdf (η s) δ x - fStar s x| ≤ (1 / δ) * (a ^ (-a) * M ^ (1 - a) *
        (stateSupDist (wOT β) η mdp.returnDist).toReal ^ (a * max 1 β)) + C * δ ^ τ := by
  intro a; have ha_pos : 0 < a := div_pos zero_lt_one (add_pos zero_lt_one hβ)
  have hm_pos : (0 : ℝ) < max 1 β := lt_max_of_lt_right hβ
  have hconst_nn : 0 ≤ a ^ (-a) * M ^ (1 - a) :=
    mul_nonneg (Real.rpow_nonneg ha_pos.le _) (Real.rpow_nonneg hM.le _)
  have hsup_bound := mdp.stateSupDist_ksEDist_le_of_bounded_pdf η hM hβ hpdf
    (fun s' ↦ .of_forall (hf_le s')); dsimp only at hsup_bound
  rw [← ENNReal.ofReal_toReal hw, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
    (mul_pos ha_pos hm_pos).le, ← ENNReal.ofReal_mul hconst_nn] at hsup_bound
  have hks_toReal : (stateSupDist ksEDist η mdp.returnDist).toReal ≤ a ^ (-a) * M ^ (1 - a) *
      (stateSupDist (wOT β) η mdp.returnDist).toReal ^ (a * max 1 β) := by
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup_bound
    rwa [ENNReal.toReal_ofReal (by positivity)] at htr
  exact (mdp.abs_approxPdf_sub_returnPdf_le η hC hτ hδ hf_nn hpdf hf_hold s x).trans (add_le_add
    (mul_le_mul_of_nonneg_left hks_toReal (by positivity)) le_rfl)
end KsBounds
end DistributionalMDP

end Papers.arxiv_2407_14175
