module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joydeep Chowdhury, Subhajit Dutta, Marc G.
   Genton, "Uniform-over-dimension convergence with application to location tests for
   high-dimensional data", arXiv:2403.16328, https://arxiv.org/abs/2403.16328. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.Algebra.Support
public import Papers.arxiv_2403_16328.Basic
public import Papers.arxiv_2403_16328.MultivariateCdf
public import Papers.arxiv_2403_16328.Tightness

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Uniform-over-Dimension Portmanteau Theorem

This module formalizes the uniform-over-dimension Portmanteau theorem (`\label{portmanteau}` from
`arXiv:2403.16328`), together with standalone implication bridges separated by their exact minimal
assumptions (such as uniform tightness vs. total variation relative compactness and countable index
sets).

## Main declarations

* `Papers.arxiv_2403_16328.tendsto_compactSupport_of_uniformContinuous`: `(ii) ⟹ (iii)` on
  arbitrary uniform spaces.
* `Papers.arxiv_2403_16328.tendstoUniformlyInDistribution_of_compactSupport_of_isTight`:
  `(iii) ⟹ (i)` on proper metric spaces assuming only `IsTightFamilyMeasures ν`.
* `Papers.arxiv_2403_16328.tendstoUniformlyInDistribution_of_uniformContinuous_of_isTight`:
  `(ii) ⟹ (i)` on proper metric spaces assuming only `IsTightFamilyMeasures ν`.
* `Papers.arxiv_2403_16328.tendsto_continuitySet_of_lipschitz`: `(iv) ⟹ (v)` on Borel
  pseudometric spaces under `IsTVRelativelyCompact ν`.
* `Papers.arxiv_2403_16328.tendstoUniformlyInDistribution_of_continuitySet`: `(v) ⟹ (i)` on
  topological spaces with `OpensMeasurableSpace` for countable index types `ι`.
* `Papers.arxiv_2403_16328.tendsto_multivariateCdf_of_continuitySet`: `(v) ⟹ (vi)` on
  `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2403_16328.tendsto_compactSupport_of_multivariateCdf`: `(vi) ⟹ (iii)` on
  `EuclideanSpace ℝ (Fin d)` for countable index types `ι`.
* `Papers.arxiv_2403_16328.portmanteau_tfae`: full 6-way equivalence of the
  uniform-over-dimension Portmanteau theorem under total variation relative compactness and
  `[Countable ι]`.

## Source correspondence

Formalizes Theorem from `arXiv:2403.16328`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter Set BoundedContinuousFunction Metric
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2403_16328

/-! ### Helper lemmas for real suprema and probability bounds -/

private lemma iSup_nonneg_of_nonneg {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ ⨆ i, f i := by
  by_cases hι : Nonempty ι
  · by_cases hb : BddAbove (range f)
    · exact (hf hι.some).trans (le_ciSup hb hι.some)
    · rw [Real.iSup_of_not_bddAbove hb]
  · rw [not_nonempty_iff] at hι; simp

private lemma iSup_lt_of_forall_le {ι : Type*} {f : ι → ℝ} {ε : ℝ} (hε : 0 < ε)
    (h : ∃ c < ε, ∀ i, f i ≤ c) : ⨆ i, f i < ε := by
  obtain ⟨c, hc, hle⟩ := h
  by_cases hι : Nonempty ι
  · exact (ciSup_le hle).trans_lt hc
  · rw [not_nonempty_iff] at hι; simpa using hε

private lemma tendsto_iSup_zero_iff {ι : Type*} {f : ℕ → ι → ℝ}
    (hf_nonneg : ∀ n p, 0 ≤ f n p) (hf_bdd : ∀ n, BddAbove (range (f n))) :
    Tendsto (fun n ↦ ⨆ p, f n p) atTop (𝓝 0) ↔ ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ p, f n p < ε := by
  rw [Metric.tendsto_atTop]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn p ↦ (le_ciSup (hf_bdd n) p).trans_lt ?_⟩
    simpa [Real.dist_eq, abs_of_nonneg (iSup_nonneg_of_nonneg (hf_nonneg n))] using hN n hn
  · obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (iSup_nonneg_of_nonneg (hf_nonneg n))]
    exact iSup_lt_of_forall_le hε ⟨ε / 2, half_lt_self hε, fun p ↦ (hN n hn p).le⟩

private lemma tendsto_iSup_zero_of_bound {ι : Type*} {f : ℕ → ι → ℝ} {g : ℕ → ℝ}
    (hf : ∀ n p, 0 ≤ f n p) (hle : ∀ n p, f n p ≤ g n) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun n ↦ ⨆ p, f n p) atTop (𝓝 0) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · exact squeeze_zero (fun n ↦ iSup_nonneg_of_nonneg (hf n)) (fun n ↦ ciSup_le (hle n)) hg

private lemma abs_probReal_sub_le_one {E : Type*} [MeasurableSpace E] (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (A : Set E) : |μ.real A - ν.real A| ≤ 1 :=
  abs_le.mpr
    ⟨by linarith [measureReal_le_one (μ := ν) (s := A), measureReal_nonneg (μ := μ) (s := A)],
     by linarith [measureReal_le_one (μ := μ) (s := A), measureReal_nonneg (μ := ν) (s := A)]⟩

private lemma bddAbove_abs_probReal_sub {ι E : Type*} [MeasurableSpace E] (μ ν : ι → Measure E)
    [∀ p, IsProbabilityMeasure (μ p)] [∀ p, IsProbabilityMeasure (ν p)] (A : Set E) :
    BddAbove (range fun p : ι ↦ |(μ p).real A - (ν p).real A|) :=
  ⟨1, by rintro _ ⟨p, rfl⟩; exact abs_probReal_sub_le_one (μ p) (ν p) A⟩

private lemma bddAbove_abs_integral_sub {ι E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (μ ν : ι → Measure E) [∀ p, IsProbabilityMeasure (μ p)]
    [∀ p, IsProbabilityMeasure (ν p)] (f : E →ᵇ ℝ) :
    BddAbove (range fun p : ι ↦ |∫ x, f x ∂(μ p) - ∫ x, f x ∂(ν p)|) := by
  refine ⟨2 * ‖f‖, ?_⟩
  rintro _ ⟨p, rfl⟩
  have hle : ∀ (ρ : Measure E) [IsProbabilityMeasure ρ], |∫ x, f x ∂ρ| ≤ ‖f‖ := fun ρ _ ↦ by
    simpa [Real.norm_eq_abs] using f.norm_integral_le_norm ρ
  exact (abs_sub _ _).trans (by linarith [hle (μ p), hle (ν p)])

private lemma abs_sub_le_three (a a' b' b : ℝ) : |a - b| ≤ |a - a'| + |a' - b'| + |b' - b| := by
  rw [show a - b = (a - a') + (a' - b') + (b' - b) by ring]
  exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)

/-! ### Standalone Portmanteau implication bridges -/

section PortmanteauBridges

/-- Uniform-over-`ι` convergence of integrals of bounded uniformly continuous functions implies
uniform-over-`ι` convergence of integrals of compactly supported continuous functions. -/
theorem tendsto_compactSupport_of_uniformContinuous {ι E : Type*}
    [UniformSpace E] [MeasurableSpace E]
    {μ : ℕ → ι → Measure E} {ν : ι → Measure E}
    (h : ∀ f : E →ᵇ ℝ, UniformContinuous f →
      Tendsto (fun n ↦ ⨆ p : ι, |∫ x, f x ∂(μ n p) - ∫ x, f x ∂(ν p)|) atTop (𝓝 0)) :
    ∀ f : E → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun n ↦ ⨆ p : ι, |∫ x, f x ∂(μ n p) - ∫ x, f x ∂(ν p)|) atTop (𝓝 0) := by
  intro f hf_cont hf_supp
  obtain ⟨C, hC⟩ := (hf_supp.isCompact_range hf_cont).isBounded.exists_norm_le
  let f_bcf : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup f hf_cont C
    fun x ↦ hC (f x) (mem_range_self x)
  have hf_uc : UniformContinuous f_bcf := hf_supp.uniformContinuous_of_continuous hf_cont
  simpa [f_bcf] using h f_bcf hf_uc

private lemma integral_cutoff_sub_bound {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (ρ : Measure E) [IsProbabilityMeasure ρ] (f h : E →ᵇ ℝ)
    (hh1 : ∀ x, h x ≤ 1) :
    |∫ x, (f * (1 - h)) x ∂ρ| ≤ (‖f‖ + 1) * (1 - ∫ x, h x ∂ρ) := by
  have hint_f : Integrable (fun x ↦ (f * (1 - h)) x) ρ := (f * (1 - h)).integrable ρ
  have hint_r : Integrable (fun x ↦ (‖f‖ + 1) * (1 - h x)) ρ :=
    ((1 - h).integrable ρ).const_mul (‖f‖ + 1)
  have hle : ∀ x, ‖(f * (1 - h)) x‖ ≤ (‖f‖ + 1) * (1 - h x) := fun x ↦ by
    have h1h : 0 ≤ 1 - h x := sub_nonneg.mpr (hh1 x)
    have hf_le : |f x| ≤ ‖f‖ + 1 := by
      have := f.norm_coe_le_norm x; rw [Real.norm_eq_abs] at this; linarith
    change ‖f x * (1 - h x)‖ ≤ (‖f‖ + 1) * (1 - h x)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1h]
    exact mul_le_mul_of_nonneg_right hf_le h1h
  calc |∫ x, (f * (1 - h)) x ∂ρ|
    _ = ‖∫ x, (f * (1 - h)) x ∂ρ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖(f * (1 - h)) x‖ ∂ρ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (‖f‖ + 1) * (1 - h x) ∂ρ := integral_mono hint_f.norm hint_r hle
    _ = (‖f‖ + 1) * ∫ x, (1 - h x) ∂ρ := integral_const_mul _ _
    _ = (‖f‖ + 1) * (1 - ∫ x, h x ∂ρ) := by
      rw [integral_sub (integrable_const _) (h.integrable ρ)]; simp

/-- Under uniform tightness of `ν`, uniform-over-`ι` convergence of integrals of compactly supported
continuous functions implies uniform-over-`ι` convergence in distribution. -/
theorem tendstoUniformlyInDistribution_of_compactSupport_of_isTight {ι E : Type*}
    [MetricSpace E] [ProperSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : ℕ → ι → Measure E} {ν : ι → Measure E}
    [∀ n p, IsProbabilityMeasure (μ n p)] [∀ p, IsProbabilityMeasure (ν p)]
    (hν : IsTightFamilyMeasures ν)
    (h : ∀ f : E → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun n ↦ ⨆ p : ι, |∫ x, f x ∂(μ n p) - ∫ x, f x ∂(ν p)|) atTop (𝓝 0)) :
    TendstoUniformlyInDistribution μ ν := by
  rw [tendstoUniformlyInDistribution_iff_forall_eps]
  intro f ε hε
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, fun _ _ p ↦ hι.elim p⟩
  set M : ℝ := ‖f‖ + 1
  have hM : 0 < M := by positivity
  set δ : ℝ := min (1 / 2) (ε / (6 * M))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_eps : δ ≤ ε / (6 * M) := min_le_right _ _
  obtain ⟨K, hK_comp, hKν⟩ := (isTightFamilyMeasures_def ν).mp hν δ hδ_pos
  have hKne : K.Nonempty := by
    by_contra hK_empty; rw [not_nonempty_iff_eq_empty] at hK_empty
    have h0 := hKν hι.some; rw [hK_empty, measureReal_empty] at h0
    linarith [min_le_left (1 / 2) (ε / (6 * M))]
  let hfun : E → ℝ := fun x ↦ max 0 (1 - infDist x K)
  have hh_cont : Continuous hfun :=
    continuous_const.max (continuous_const.sub (continuous_infDist_pt K))
  have hh0 : ∀ x, 0 ≤ hfun x := fun _ ↦ le_max_left _ _
  have hh1 : ∀ x, hfun x ≤ 1 := fun _ ↦ max_le zero_le_one (sub_le_self 1 infDist_nonneg)
  have hh_out : ∀ x ∉ cthickening 1 K, hfun x = 0 := fun x hx ↦ by
    rw [mem_cthickening_iff, not_le] at hx
    have hlt := ENNReal.toReal_strict_mono (infEDist_ne_top hKne) hx
    rw [ENNReal.toReal_ofReal zero_le_one] at hlt; change 1 < infDist x K at hlt
    exact max_eq_left (by linarith)
  have hh_supp : HasCompactSupport hfun := HasCompactSupport.intro hK_comp.cthickening hh_out
  let hb : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup hfun hh_cont 1 fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hh0 x)]; exact hh1 x
  obtain ⟨N₁, hN₁⟩ := (tendsto_iSup_zero_iff (fun _ _ ↦ abs_nonneg _)
    (fun n ↦ bddAbove_abs_integral_sub (μ n) ν hb)).mp
    (h hfun hh_cont hh_supp) (ε / (6 * M)) (by positivity)
  obtain ⟨N₂, hN₂⟩ := (tendsto_iSup_zero_iff (fun _ _ ↦ abs_nonneg _)
    (fun n ↦ bddAbove_abs_integral_sub (μ n) ν (f * hb))).mp
    (h (fun x ↦ f x * hfun x) (f.continuous.mul hh_cont) hh_supp.mul_left) (ε / 3) (by positivity)
  refine ⟨max N₁ N₂, fun n hn p ↦ ?_⟩
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have hν_int_ge : (ν p).real K ≤ ∫ x, hb x ∂(ν p) := by
    have h1 := integral_mono ((integrable_const (1 : ℝ)).indicator hK_meas) (hb.integrable (ν p))
      fun x ↦ by by_cases hx : x ∈ K <;> simp [hx, hb, hfun, infDist_zero_of_mem, hh0 x]
    rwa [integral_indicator hK_meas, setIntegral_const, smul_eq_mul, mul_one] at h1
  have hν_tail : 1 - ∫ x, hb x ∂(ν p) < ε / (6 * M) := by linarith [hKν p]
  have hsum : ε / (6 * M) + ε / (6 * M) = ε / (3 * M) := by field_simp; ring
  have hμ_tail : 1 - ∫ x, hb x ∂(μ n p) < ε / (3 * M) := by
    linarith [(abs_lt.mp (hN₁ n (le_of_max_le_left hn) p)).1, hsum]
  have hsplit : ∀ (ρ : Measure E) [IsProbabilityMeasure ρ],
      ∫ x, f x ∂ρ = ∫ x, (f * (1 - hb)) x ∂ρ + ∫ x, (f * hb) x ∂ρ := fun ρ _ ↦ by
    rw [← integral_add ((f * (1 - hb)).integrable ρ) ((f * hb).integrable ρ)]
    congr 1; ext x; change f x = f x * (1 - hb x) + f x * hb x; ring
  have htail_bd : ∀ (ρ : Measure E) [IsProbabilityMeasure ρ] {c : ℝ},
      1 - ∫ x, hb x ∂ρ < c / M → |∫ x, (f * (1 - hb)) x ∂ρ| < c := fun ρ _ c hc ↦
    (integral_cutoff_sub_bound ρ f hb hh1).trans_lt
      ((mul_lt_mul_of_pos_left hc hM).trans_eq (by field_simp))
  have hb1 := htail_bd (μ n p) (c := ε / 3) (by rwa [div_div])
  have hb3 := htail_bd (ν p) (c := ε / 6) (by rwa [div_div])
  have hb2 := hN₂ n (le_of_max_le_right hn) p
  rw [hsplit (μ n p), hsplit (ν p),
    show (∫ x, (f * (1 - hb)) x ∂(μ n p) + ∫ x, (f * hb) x ∂(μ n p)) -
      (∫ x, (f * (1 - hb)) x ∂(ν p) + ∫ x, (f * hb) x ∂(ν p)) =
      (∫ x, (f * (1 - hb)) x ∂(μ n p) - ∫ x, (f * (1 - hb)) x ∂(ν p)) +
      (∫ x, (f * hb) x ∂(μ n p) - ∫ x, (f * hb) x ∂(ν p)) by ring]
  linarith [abs_add_le (∫ x, (f * (1 - hb)) x ∂(μ n p) - ∫ x, (f * (1 - hb)) x ∂(ν p))
    (∫ x, (f * hb) x ∂(μ n p) - ∫ x, (f * hb) x ∂(ν p)),
    abs_sub (∫ x, (f * (1 - hb)) x ∂(μ n p)) (∫ x, (f * (1 - hb)) x ∂(ν p))]

/-- Under uniform tightness of `ν`, uniform-over-`ι` convergence of integrals of bounded uniformly
continuous functions implies uniform-over-`ι` convergence in distribution. -/
theorem tendstoUniformlyInDistribution_of_uniformContinuous_of_isTight {ι E : Type*}
    [MetricSpace E] [ProperSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : ℕ → ι → Measure E} {ν : ι → Measure E}
    [∀ n p, IsProbabilityMeasure (μ n p)] [∀ p, IsProbabilityMeasure (ν p)]
    (hν : IsTightFamilyMeasures ν)
    (h : ∀ f : E →ᵇ ℝ, UniformContinuous f →
      Tendsto (fun n ↦ ⨆ p : ι, |∫ x, f x ∂(μ n p) - ∫ x, f x ∂(ν p)|) atTop (𝓝 0)) :
    TendstoUniformlyInDistribution μ ν :=
  tendstoUniformlyInDistribution_of_compactSupport_of_isTight hν
    (tendsto_compactSupport_of_uniformContinuous h)

/-- Under total variation relative compactness of `ν`, uniform-over-`ι` convergence of integrals of
bounded Lipschitz functions implies uniform-over-`ι` convergence of probabilities of common
`ν`-continuity sets. -/
theorem tendsto_continuitySet_of_lipschitz {ι E : Type*}
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : ℕ → ι → Measure E} {ν : ι → Measure E}
    [∀ n p, IsProbabilityMeasure (μ n p)] [∀ p, IsProbabilityMeasure (ν p)]
    (hν : IsTVRelativelyCompact ν)
    (h : ∀ (f : E →ᵇ ℝ) (K : ℝ≥0), LipschitzWith K f →
      Tendsto (fun n ↦ ⨆ p : ι, |∫ x, f x ∂(μ n p) - ∫ x, f x ∂(ν p)|) atTop (𝓝 0)) :
    ∀ A : Set E, MeasurableSet A → (∀ p, ν p (frontier A) = 0) →
      Tendsto (fun n ↦ ⨆ p : ι, |(μ n p).real A - (ν p).real A|) atTop (𝓝 0) := by
  intro A hA_meas hA_fr
  rw [tendsto_iSup_zero_iff (fun _ _ ↦ abs_nonneg _)
    fun n ↦ bddAbove_abs_probReal_sub (μ n) ν A]
  intro ε hε
  obtain ⟨g, u, K, hLg, hLu, _, hgle, hleu, _, _, hdiff_pt⟩ :=
    exists_lipschitz_sandwich_of_isTVRelativelyCompact hν hA_fr (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := (tendsto_iSup_zero_iff (fun _ _ ↦ abs_nonneg _)
    (fun n ↦ bddAbove_abs_integral_sub (μ n) ν g)).mp (h g K hLg) (ε / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := (tendsto_iSup_zero_iff (fun _ _ ↦ abs_nonneg _)
    (fun n ↦ bddAbove_abs_integral_sub (μ n) ν u)).mp (h u K hLu) (ε / 4) (by positivity)
  refine ⟨max N₁ N₂, fun n hn p ↦ ?_⟩
  have hind : ∀ (ρ : Measure E) [IsProbabilityMeasure ρ],
      ∫ x, g x ∂ρ ≤ ρ.real A ∧ ρ.real A ≤ ∫ x, u x ∂ρ := fun ρ _ ↦ by
    rw [← integral_indicator_one hA_meas]
    exact ⟨integral_mono (g.integrable ρ) ((integrable_const (1 : ℝ)).indicator hA_meas) hgle,
      integral_mono ((integrable_const (1 : ℝ)).indicator hA_meas) (u.integrable ρ) hleu⟩
  have hμ_bound := hind (μ n p); have hν_bound := hind (ν p)
  have h2 := hdiff_pt p
  rw [integral_sub (u.integrable (ν p)) (g.integrable (ν p))] at h2
  have h1u := abs_lt.mp (hN₂ n (le_of_max_le_right hn) p)
  have h1g := abs_lt.mp (hN₁ n (le_of_max_le_left hn) p)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma frontier_preimage_Ioi_subset {E : Type*} [TopologicalSpace E]
    {g : E → ℝ} (hg : Continuous g) (t : ℝ) :
    frontier {x : E | t < g x} ⊆ {x : E | g x = t} := fun x hx ↦ by
  have hopen : IsOpen (g ⁻¹' Ioi t) := isOpen_Ioi.preimage hg
  rw [show {x : E | t < g x} = g ⁻¹' Ioi t from rfl, frontier, hopen.interior_eq] at hx
  have hx1 : x ∈ g ⁻¹' Ici t :=
    (closure_minimal (preimage_mono Ioi_subset_Ici_self) (isClosed_Ici.preimage hg)) hx.1
  have hx2 : x ∉ g ⁻¹' Ioi t := hx.2
  simp only [mem_preimage, mem_Ici, mem_Ioi, not_lt] at hx1 hx2
  exact le_antisymm hx2 hx1

private lemma integral_bcf_nonneg_eq_Ioc {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (ρ : Measure E) [IsProbabilityMeasure ρ]
    (g : E →ᵇ ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∫ x, g x ∂ρ = ∫ t in Ioc 0 ‖g‖, ρ.real {x | t < g x} := by
  rw [(g.integrable ρ).integral_eq_integral_meas_lt (Eventually.of_forall hg)]
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero nullMeasurableSet_Ioi Ioc_subset_Ioi_self
    (Eventually.of_forall fun t ht ↦ ?_)
  have ht_gt : ‖g‖ < t := by
    simp only [Set.mem_sdiff, mem_Ioi, mem_Ioc, not_and, not_le] at ht; exact ht.2 ht.1
  have hempty : {x : E | t < g x} = ∅ := by
    ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    have hx := g.norm_coe_le_norm x; rw [Real.norm_eq_abs] at hx
    exact ((le_abs_self _).trans hx).trans ht_gt.le
  simp [hempty]

private lemma tendsto_nonneg_bcf_of_continuitySet {ι E : Type*}
    [Countable ι] [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : ℕ → ι → Measure E} {ν : ι → Measure E}
    [∀ n p, IsProbabilityMeasure (μ n p)] [∀ p, IsProbabilityMeasure (ν p)]
    (h : ∀ A : Set E, MeasurableSet A → (∀ p, ν p (frontier A) = 0) →
      Tendsto (fun n ↦ ⨆ p : ι, |(μ n p).real A - (ν p).real A|) atTop (𝓝 0))
    (g : E →ᵇ ℝ) (hg : ∀ x, 0 ≤ g x) :
    Tendsto (fun n ↦ ⨆ p : ι, |∫ x, g x ∂(μ n p) - ∫ x, g x ∂(ν p)|) atTop (𝓝 0) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  let G : ℕ → ℝ → ℝ := fun n t ↦
    ⨆ p : ι, |(μ n p).real {x | t < g x} - (ν p).real {x | t < g x}|
  have hG_meas : ∀ n, Measurable (G n) := fun n ↦ Measurable.iSup fun p ↦ by
    have h1 : Antitone (fun t : ℝ ↦ (μ n p).real {x | t < g x}) :=
      fun _ _ hst ↦ measureReal_mono fun _ hx ↦ hst.trans_lt hx
    have h2 : Antitone (fun t : ℝ ↦ (ν p).real {x | t < g x}) :=
      fun _ _ hst ↦ measureReal_mono fun _ hx ↦ hst.trans_lt hx
    exact continuous_abs.measurable.comp (h1.measurable.sub h2.measurable)
  have hG_bound : ∀ n t, ‖G n t‖ ≤ (1 : ℝ) := fun n t ↦ by
    have h0 : 0 ≤ G n t := iSup_nonneg_of_nonneg fun _ ↦ abs_nonneg _
    have h1 : G n t ≤ 1 := ciSup_le fun p ↦ abs_probReal_sub_le_one (μ n p) (ν p) {x | t < g x}
    rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have hbad_count : ({t : ℝ | ∃ p : ι, 0 < ν p {x | g x = t}}).Countable := by
    have heq : {t : ℝ | ∃ p : ι, 0 < ν p {x | g x = t}} =
        ⋃ p : ι, {t : ℝ | 0 < ν p {x | g x = t}} := by ext t; simp
    rw [heq]
    exact countable_iUnion fun p ↦ Measure.countable_meas_level_set_pos g.continuous.measurable
  have hG_ae_lim : ∀ᵐ t ∂(volume.restrict (Ioc 0 ‖g‖)),
      Tendsto (fun n ↦ G n t) atTop (𝓝 0) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [hbad_count.ae_notMem volume] with t ht
    simp only [not_exists, not_lt, nonpos_iff_eq_zero] at ht
    exact h {x | t < g x} (isOpen_Ioi.preimage g.continuous).measurableSet
      fun p ↦ measure_mono_null (frontier_preimage_Ioi_subset g.continuous t) (ht p)
  have hG_int_tend : Tendsto (fun n ↦ ∫ t in Ioc 0 ‖g‖, G n t) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (hG_meas n).aestronglyMeasurable) (integrableOn_const measure_Ioc_lt_top.ne)
      (fun n ↦ Eventually.of_forall (hG_bound n)) hG_ae_lim
  refine tendsto_iSup_zero_of_bound (fun _ _ ↦ abs_nonneg _) (fun n p ↦ ?_) hG_int_tend
  have hmeas_antitone : ∀ (ρ : Measure E) [IsProbabilityMeasure ρ],
      IntegrableOn (fun t ↦ ρ.real {x | t < g x}) (Ioc 0 ‖g‖) volume := fun ρ _ ↦ by
    have hm : Antitone (fun t : ℝ ↦ ρ.real {x | t < g x}) :=
      fun _ _ hst ↦ measureReal_mono fun _ hx ↦ hst.trans_lt hx
    refine Integrable.of_bound hm.measurable.aestronglyMeasurable 1 (Eventually.of_forall fun _ ↦
      by rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  rw [integral_bcf_nonneg_eq_Ioc (μ n p) g hg, integral_bcf_nonneg_eq_Ioc (ν p) g hg,
    ← integral_sub (hmeas_antitone (μ n p)) (hmeas_antitone (ν p))]
  have hG_int : Integrable (G n) (volume.restrict (Ioc 0 ‖g‖)) :=
    Integrable.of_bound (hG_meas n).aestronglyMeasurable 1 (Eventually.of_forall (hG_bound n))
  calc |∫ t in Ioc 0 ‖g‖, ((μ n p).real {x | t < g x} - (ν p).real {x | t < g x})|
    _ = ‖∫ t in Ioc 0 ‖g‖, ((μ n p).real {x | t < g x} - (ν p).real {x | t < g x})‖ :=
      (Real.norm_eq_abs _).symm
    _ ≤ ∫ t in Ioc 0 ‖g‖, ‖(μ n p).real {x | t < g x} - (ν p).real {x | t < g x}‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioc 0 ‖g‖, G n t := by
      refine integral_mono ((hmeas_antitone (μ n p)).sub (hmeas_antitone (ν p))).norm hG_int
        fun t ↦ ?_
      rw [Real.norm_eq_abs]
      exact le_ciSup (bddAbove_abs_probReal_sub (μ n) ν {x | t < g x}) p

private noncomputable def nonnegPartBCF {E : Type*} [TopologicalSpace E] (f : E →ᵇ ℝ) : E →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ max (f x) 0) (f.continuous.max continuous_const) ‖f‖ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      have hf := f.norm_coe_le_norm x; rw [Real.norm_eq_abs] at hf
      exact max_le ((le_abs_self _).trans hf) (norm_nonneg f)

/-- For a countable index type `ι`, uniform-over-`ι` convergence of probabilities of common
`ν`-continuity sets implies uniform-over-`ι` convergence in distribution. -/
theorem tendstoUniformlyInDistribution_of_continuitySet {ι E : Type*}
    [Countable ι] [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : ℕ → ι → Measure E} {ν : ι → Measure E}
    [∀ n p, IsProbabilityMeasure (μ n p)] [∀ p, IsProbabilityMeasure (ν p)]
    (h : ∀ A : Set E, MeasurableSet A → (∀ p, ν p (frontier A) = 0) →
      Tendsto (fun n ↦ ⨆ p : ι, |(μ n p).real A - (ν p).real A|) atTop (𝓝 0)) :
    TendstoUniformlyInDistribution μ ν := by
  rw [tendstoUniformlyInDistribution_def]; intro f
  let fp := nonnegPartBCF f
  let fm := nonnegPartBCF (-f)
  have hfp_tend := tendsto_nonneg_bcf_of_continuitySet h fp (fun _ ↦ le_max_right _ _)
  have hfm_tend := tendsto_nonneg_bcf_of_continuitySet h fm (fun _ ↦ le_max_right _ _)
  refine tendsto_iSup_zero_of_bound (fun _ _ ↦ abs_nonneg _) (fun n p ↦ ?_)
    (by simpa using hfp_tend.add hfm_tend)
  have hsplit : ∀ (ρ : Measure E) [IsProbabilityMeasure ρ],
      ∫ x, f x ∂ρ = ∫ x, fp x ∂ρ - ∫ x, fm x ∂ρ := fun ρ _ ↦ by
    rw [← integral_sub (fp.integrable ρ) (fm.integrable ρ)]
    congr 1; ext x; change f x = max (f x) 0 - max (-f x) 0
    rcases le_total (f x) 0 with hx | hx
    · simp [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
    · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
  rw [hsplit (μ n p), hsplit (ν p), show (∫ x, fp x ∂(μ n p) - ∫ x, fm x ∂(μ n p)) -
      (∫ x, fp x ∂(ν p) - ∫ x, fm x ∂(ν p)) =
      (∫ x, fp x ∂(μ n p) - ∫ x, fp x ∂(ν p)) -
      (∫ x, fm x ∂(μ n p) - ∫ x, fm x ∂(ν p)) by ring]
  exact (abs_sub _ _).trans (add_le_add
    (le_ciSup (bddAbove_abs_integral_sub (μ n) ν fp) p)
    (le_ciSup (bddAbove_abs_integral_sub (μ n) ν fm) p))

private lemma isClosed_orthant {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    IsClosed {y : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, y i ≤ x i} := by
  rw [show {y : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, y i ≤ x i} =
      ⋂ i : Fin d, (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) ⁻¹' Iic (x i) by ext y; simp]
  exact isClosed_iInter fun i ↦ isClosed_Iic.preimage (EuclideanSpace.proj i).continuous

/-- Uniform-over-`ι` convergence of probabilities of common `ν`-continuity sets implies
uniform-over-`ι` convergence of multivariate CDFs at common continuity points. -/
theorem tendsto_multivariateCdf_of_continuitySet {ι : Type*} {d : ℕ}
    {μ : ℕ → ι → Measure (EuclideanSpace ℝ (Fin d))}
    {ν : ι → Measure (EuclideanSpace ℝ (Fin d))}
    [∀ p, IsFiniteMeasure (ν p)]
    (h : ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A → (∀ p, ν p (frontier A) = 0) →
      Tendsto (fun n ↦ ⨆ p : ι, |(μ n p).real A - (ν p).real A|) atTop (𝓝 0)) :
    ∀ x : EuclideanSpace ℝ (Fin d), (∀ p, ContinuousAt (multivariateCdf (ν p)) x) →
      Tendsto (fun n ↦ ⨆ p : ι, |multivariateCdf (μ n p) x - multivariateCdf (ν p) x|)
        atTop (𝓝 0) := by
  intro x hx
  simp_rw [multivariateCdf_def]
  exact h {y | ∀ i : Fin d, y i ≤ x i} (isClosed_orthant x).measurableSet
    fun p ↦ measure_frontier_orthant_eq_zero_of_continuousAt (hx p)

private lemma measurableSet_rect {d : ℕ} (a b : Fin d → ℝ) :
    MeasurableSet {y : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, y i ∈ Ioc (a i) (b i)} := by
  have heq : {y : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, y i ∈ Ioc (a i) (b i)} =
      ⋂ i : Fin d, (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) ⁻¹' Ioc (a i) (b i) := by
    ext y; simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Ioc.preimage (EuclideanSpace.proj i).continuous.measurable

private lemma exists_grid_avoiding_countable {B : Set ℝ} (hB : B.Countable)
    {s δ : ℝ} (hs : 0 < s) (hs_not : s ∉ B) (hms_not : -s ∉ B) (hδ : 0 < δ) :
    ∃ (N : ℕ) (t : Fin (N + 2) → ℝ),
      t 0 = -s ∧ t (Fin.last (N + 1)) = s ∧ (∀ j, t j ∉ B) ∧
      (∀ j : Fin (N + 1), t j.castSucc < t j.succ) ∧
      (∀ j : Fin (N + 1), t j.succ - t j.castSucc < δ) := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < δ / (4 * s) by positivity)
  set h : ℝ := 2 * s / ((N + 1 : ℕ) : ℝ)
  have hh_pos : 0 < h := by positivity
  have hh_lt : h < δ / 2 := by
    have h1 : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) < δ / (4 * s) := by
      simpa [Nat.cast_add, Nat.cast_one] using hN
    have hs_ne : s ≠ 0 := hs.ne'
    calc h = (2 * s) * (1 / ((N + 1 : ℕ) : ℝ)) := by ring
      _ < (2 * s) * (δ / (4 * s)) := mul_lt_mul_of_pos_left h1 (by positivity)
      _ = δ / 2 := by field_simp; ring
  have hdense : Dense Bᶜ := Set.Countable.dense_compl ℝ hB
  let u : ℕ → ℝ := fun j ↦ -s + (j : ℝ) * h
  have hinter : ∀ j : Fin (N + 2), j.1 ≠ 0 → j.1 ≠ N + 1 →
      ∃ r ∈ Ioo (u j.1 - h / 4) (u j.1 + h / 4), r ∉ B := fun j _ _ ↦ by
    obtain ⟨r, hrB, hrI⟩ := hdense.exists_mem_open
      (isOpen_Ioo (a := u j.1 - h / 4) (b := u j.1 + h / 4))
      ⟨u j.1, mem_Ioo.mpr ⟨by linarith, by linarith⟩⟩
    exact ⟨r, hrI, hrB⟩
  choose! r hr_mem hr_not using hinter
  let t : Fin (N + 2) → ℝ := fun j ↦
    if hj0 : j.1 = 0 then -s else if hjlast : j.1 = N + 1 then s else r j
  have ht_bounds : ∀ j : Fin (N + 2), u j.1 - h / 4 ≤ t j ∧ t j ≤ u j.1 + h / 4 := by
    intro j; dsimp [t]; split_ifs with hj0 hjlast
    · have hu : u j.1 = -s := by simp [u, hj0]
      rw [hu]; constructor <;> linarith
    · have hu : u j.1 = s := by
        simp only [u, hjlast]; dsimp [h]
        have hN0 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp; ring
      rw [hu]; constructor <;> linarith
    · exact ⟨(hr_mem j hj0 hjlast).1.le, (hr_mem j hj0 hjlast).2.le⟩
  refine ⟨N, t, by simp [t], by simp [t], fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · dsimp [t]; split_ifs with hj0 hjlast
    · exact hms_not
    · exact hs_not
    · exact hr_not j hj0 hjlast
  · have hlow := (ht_bounds j.succ).1; have hhigh := (ht_bounds j.castSucc).2
    have hu_step : u j.succ.1 - u j.castSucc.1 = h := by
      simp only [u, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring
    linarith
  · have hhigh := (ht_bounds j.succ).2; have hlow := (ht_bounds j.castSucc).1
    have hu_step : u j.succ.1 - u j.castSucc.1 = h := by
      simp only [u, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring
    linarith

private lemma exists_unique_grid_cell {N : ℕ} {t : Fin (N + 2) → ℝ}
    (ht_mono : ∀ j : Fin (N + 1), t j.castSucc < t j.succ) {r : ℝ}
    (hr_low : t 0 < r) (hr_high : r ≤ t (Fin.last (N + 1))) :
    ∃! j : Fin (N + 1), r ∈ Ioc (t j.castSucc) (t j.succ) := by
  have ht_strict : StrictMono t := Fin.strictMono_iff_lt_succ.mpr ht_mono
  let S : Finset (Fin (N + 2)) := Finset.univ.filter fun k ↦ r ≤ t k
  have hS_ne : S.Nonempty := ⟨Fin.last (N + 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_high⟩⟩
  let k₀ : Fin (N + 2) := S.min' hS_ne
  have hk₀_mem : r ≤ t k₀ := (Finset.mem_filter.mp (S.min'_mem hS_ne)).2
  have hk₀_pos : 0 < k₀.1 := by
    by_contra h0
    have hk0 : k₀ = 0 := Fin.ext (Nat.eq_zero_of_not_pos h0)
    linarith [hk0 ▸ hk₀_mem]
  let j : Fin (N + 1) := ⟨k₀.1 - 1, by omega⟩
  have hj_succ : j.succ = k₀ := Fin.ext (by simp [j]; omega)
  have hj_cast_lt : j.castSucc < k₀ := hj_succ ▸ Fin.castSucc_lt_succ
  have hj_low : t j.castSucc < r := by
    by_contra hle; rw [not_lt] at hle
    exact not_lt_of_ge
      (Finset.min'_le S j.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)) hj_cast_lt
  refine ⟨j, ⟨hj_low, hj_succ ▸ hk₀_mem⟩, fun m hm ↦ ?_⟩
  rcases lt_trichotomy m j with hmj | rfl | hjm
  · linarith [hm.2, ht_strict.monotone (Fin.succ_le_castSucc_iff.mpr hmj), hj_low]
  · rfl
  · linarith [hm.1, ht_strict.monotone (Fin.succ_le_castSucc_iff.mpr hjm), hj_succ ▸ hk₀_mem]

private lemma tendsto_rect_of_multivariateCdf {ι : Type*} {d : ℕ}
    {μ : ℕ → ι → Measure (EuclideanSpace ℝ (Fin d))}
    {ν : ι → Measure (EuclideanSpace ℝ (Fin d))}
    [∀ n p, IsProbabilityMeasure (μ n p)] [∀ p, IsProbabilityMeasure (ν p)]
    (h : ∀ x : EuclideanSpace ℝ (Fin d), (∀ p, ContinuousAt (multivariateCdf (ν p)) x) →
      Tendsto (fun n ↦ ⨆ p : ι, |multivariateCdf (μ n p) x - multivariateCdf (ν p) x|)
        atTop (𝓝 0))
    {a b : Fin d → ℝ} (hab : ∀ i : Fin d, a i < b i)
    (ha : ∀ i p, ν p {y | y i = a i} = 0) (hb : ∀ i p, ν p {y | y i = b i} = 0) :
    Tendsto (fun n ↦ ⨆ p : ι,
      |(μ n p).real {y | ∀ i : Fin d, y i ∈ Ioc (a i) (b i)} -
        (ν p).real {y | ∀ i : Fin d, y i ∈ Ioc (a i) (b i)}|) atTop (𝓝 0) := by
  let corner : Finset (Fin d) → EuclideanSpace ℝ (Fin d) := fun s ↦
    WithLp.toLp 2 (fun i ↦ if i ∈ s then a i else b i)
  have hcorner_cont : ∀ s : Finset (Fin d), ∀ p : ι,
      ContinuousAt (multivariateCdf (ν p)) (corner s) := fun s p ↦
    continuousAt_multivariateCdf_of_measure_coord_eq_zero fun i ↦ by
      dsimp [corner]; split_ifs <;> [exact ha i p; exact hb i p]
  have hcorner_bdd : ∀ (s : Finset (Fin d)) (n : ℕ), BddAbove (range fun p : ι ↦
      |multivariateCdf (μ n p) (corner s) - multivariateCdf (ν p) (corner s)|) := fun s n ↦
    ⟨2, by
      rintro _ ⟨p, rfl⟩
      exact (abs_sub _ _).trans (by
        linarith [abs_of_nonneg (multivariateCdf_nonneg (μ n p) (corner s)),
          multivariateCdf_le_one (μ n p) (corner s),
          abs_of_nonneg (multivariateCdf_nonneg (ν p) (corner s)),
          multivariateCdf_le_one (ν p) (corner s)])⟩
  refine tendsto_iSup_zero_of_bound (fun _ _ ↦ abs_nonneg _) (fun n p ↦ ?_)
    (by simpa using tendsto_finsetSum Finset.univ fun s _ ↦ h (corner s) (hcorner_cont s))
  rw [measureReal_rect_eq_sum_multivariateCdf (μ n p) hab,
    measureReal_rect_eq_sum_multivariateCdf (ν p) hab, ← Finset.sum_sub_distrib]
  calc |∑ s : Finset (Fin d), ((-1 : ℝ) ^ s.card * multivariateCdf (μ n p) (corner s) -
        (-1 : ℝ) ^ s.card * multivariateCdf (ν p) (corner s))|
    _ ≤ ∑ s : Finset (Fin d), |(-1 : ℝ) ^ s.card * multivariateCdf (μ n p) (corner s) -
        (-1 : ℝ) ^ s.card * multivariateCdf (ν p) (corner s)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s : Finset (Fin d),
        |multivariateCdf (μ n p) (corner s) - multivariateCdf (ν p) (corner s)| :=
      Finset.sum_congr rfl fun s _ ↦ by
        rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    _ ≤ ∑ s : Finset (Fin d), ⨆ q : ι,
        |multivariateCdf (μ n q) (corner s) - multivariateCdf (ν q) (corner s)| :=
      Finset.sum_le_sum fun s _ ↦ le_ciSup (hcorner_bdd s n) p

/-- For a countable index type `ι`, uniform-over-`ι` convergence of multivariate CDFs at common
continuity points implies uniform-over-`ι` convergence of integrals of compactly supported
continuous functions. -/
theorem tendsto_compactSupport_of_multivariateCdf {ι : Type*} [Countable ι] {d : ℕ}
    {μ : ℕ → ι → Measure (EuclideanSpace ℝ (Fin d))}
    {ν : ι → Measure (EuclideanSpace ℝ (Fin d))}
    [∀ n p, IsProbabilityMeasure (μ n p)] [∀ p, IsProbabilityMeasure (ν p)]
    (h : ∀ x : EuclideanSpace ℝ (Fin d), (∀ p, ContinuousAt (multivariateCdf (ν p)) x) →
      Tendsto (fun n ↦ ⨆ p : ι, |multivariateCdf (μ n p) x - multivariateCdf (ν p) x|)
        atTop (𝓝 0)) :
    ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun n ↦ ⨆ p : ι, |∫ x, f x ∂(μ n p) - ∫ x, f x ∂(ν p)|) atTop (𝓝 0) := by
  intro f hf_cont hf_supp
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hdiff_zero : ∀ n p, |∫ x, f x ∂(μ n p) - ∫ x, f x ∂(ν p)| = 0 := fun n p ↦ by
      have hf_eq : ∀ x, f x = f 0 := fun x ↦ by rw [Subsingleton.elim x 0]
      simp_rw [hf_eq]; simp
    simp_rw [hdiff_zero]; simp
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK_comp, hK_zero⟩ := exists_compact_iff_hasCompactSupport.mpr hf_supp
  obtain ⟨R₀, hR₀⟩ := hK_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let B : Set ℝ := {u : ℝ | ∃ (p : ι) (i : Fin d), 0 < ν p {y | y i = u}}
  have hB_count : B.Countable := by
    have heq : B = ⋃ (p : ι) (i : Fin d), {u : ℝ | 0 < ν p {y | y i = u}} := by
      ext u; simp only [B, mem_iUnion, mem_ofPred_eq]
    rw [heq]
    exact countable_iUnion fun p ↦ countable_iUnion fun i ↦
      Measure.countable_meas_level_set_pos (EuclideanSpace.proj i).continuous.measurable
  let B' : Set ℝ := B ∪ Neg.neg '' B
  have hdense' : Dense B'ᶜ := Set.Countable.dense_compl ℝ (hB_count.union (hB_count.image Neg.neg))
  obtain ⟨s, hs_not, hs_gt⟩ :=
    hdense'.exists_mem_open isOpen_Ioi ⟨max R₀ 0 + 1, mem_Ioi.mpr (by linarith)⟩
  have hs_pos : 0 < s := (le_max_right R₀ 0).trans_lt hs_gt
  have hs_R0 : R₀ < s := (le_max_left R₀ 0).trans_lt hs_gt
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuous_iff.mp
    (hf_supp.uniformContinuous_of_continuous hf_cont) (ε / 3) (by positivity)
  obtain ⟨N, t, ht0, htlast, ht_notB, ht_mono, ht_step⟩ :=
    exists_grid_avoiding_countable hB_count hs_pos (fun hB ↦ hs_not (Or.inl hB))
      (fun hB ↦ hs_not (Or.inr ⟨-s, hB, neg_neg s⟩)) (show 0 < δ / Real.sqrt d by positivity)
  have ht_strict : StrictMono t := Fin.strictMono_iff_lt_succ.mpr ht_mono
  let cell : (Fin d → Fin (N + 1)) → Set (EuclideanSpace ℝ (Fin d)) := fun α ↦
    {y | ∀ i : Fin d, y i ∈ Ioc (t (α i).castSucc) (t (α i).succ)}
  let mid : (Fin d → Fin (N + 1)) → EuclideanSpace ℝ (Fin d) := fun α ↦
    WithLp.toLp 2 (fun i ↦ (t (α i).castSucc + t (α i).succ) / 2)
  have hmid_mem : ∀ α, mid α ∈ cell α := fun α i ↦ by
    have hstep := ht_mono (α i); dsimp [mid]; exact ⟨by linarith, by linarith⟩
  have hcell_meas : ∀ α, MeasurableSet (cell α) := fun α ↦
    measurableSet_rect (fun i ↦ t (α i).castSucc) (fun i ↦ t (α i).succ)
  have hcell_disj : Pairwise fun α β ↦ Disjoint (cell α) (cell β) := fun α β hαβ ↦ by
    dsimp only; rw [disjoint_left]; intro y hyα hyβ; apply hαβ; ext i
    have huniq := exists_unique_grid_cell ht_mono
      ((ht_strict.monotone (Fin.zero_le _)).trans_lt (hyα i).1)
      ((hyα i).2.trans (ht_strict.monotone (Fin.le_last _)))
    exact congrArg Fin.val (huniq.unique (hyα i) (hyβ i))
  have hK_cov : K ⊆ ⋃ α, cell α := fun y hyK ↦ by
    have hy_box : ∀ i : Fin d, y i ∈ Ioc (-s) s := fun i ↦ by
      have hcoord : |y i| ≤ dist y 0 := by simpa [Real.dist_eq] using PiLp.dist_apply_le y 0 i
      have habs : |y i| < s := hcoord.trans_lt ((mem_closedBall.mp (hR₀ hyK)).trans_lt hs_R0)
      exact ⟨(abs_lt.mp habs).1, (abs_lt.mp habs).2.le⟩
    choose α hα using fun i : Fin d ↦ (exists_unique_grid_cell ht_mono (ht0.symm ▸ (hy_box i).1)
      (htlast.symm ▸ (hy_box i).2)).exists
    exact mem_iUnion.mpr ⟨α, hα⟩
  have hcell_diam : ∀ α, ∀ y ∈ cell α, dist y (mid α) < δ := fun α y hy ↦ by
    rw [EuclideanSpace.dist_eq]
    have hterm : ∀ i : Fin d, dist (y i) ((mid α) i) ^ 2 < (δ / Real.sqrt d) ^ 2 := fun i ↦ by
      have hdist_le : |y i - (mid α) i| < t (α i).succ - t (α i).castSucc := by
        rw [abs_lt]
        constructor <;> linarith [(hy i).1, (hy i).2, (hmid_mem α i).1, (hmid_mem α i).2]
      exact (sq_lt_sq₀ dist_nonneg (by positivity)).mpr
        ((Real.dist_eq _ _).symm ▸ hdist_le.trans (ht_step (α i)))
    refine (Real.sqrt_lt' hδ_pos).mpr ?_
    calc ∑ i : Fin d, dist (y i) ((mid α) i) ^ 2
      _ < ∑ _i : Fin d, (δ / Real.sqrt d) ^ 2 :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hterm i
      _ = δ ^ 2 := by
        have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
          Real.sq_sqrt hd_pos.le, mul_div_cancel₀ _ hd_pos.ne']
  let c : (Fin d → Fin (N + 1)) → ℝ := fun α ↦ f (mid α)
  let f₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ∑ α, (cell α).indicator (fun _ ↦ c α) y
  have hf_approx : ∀ y, |f y - f₁ y| < ε / 3 := fun y ↦ by
    by_cases hy : ∃ α, y ∈ cell α
    · obtain ⟨α₀, hyα₀⟩ := hy
      have hf₁_eq : f₁ y = c α₀ := by
        dsimp [f₁]; rw [Finset.sum_eq_single α₀]
        · simp [hyα₀]
        · intro β _ hβα; rw [indicator_of_notMem ((hcell_disj hβα.symm).notMem_of_mem_left hyα₀)]
        · intro hmem; exact absurd (Finset.mem_univ α₀) hmem
      rw [hf₁_eq]; exact Real.dist_eq _ _ ▸ hδ_uc (hcell_diam α₀ y hyα₀)
    · push Not at hy
      have hyK : y ∉ K := fun hm ↦ by obtain ⟨α, hα⟩ := mem_iUnion.mp (hK_cov hm); exact hy α hα
      rw [hK_zero y hyK, show f₁ y = 0 from Finset.sum_eq_zero fun α _ ↦ by simp [hy α],
        sub_zero, abs_zero]; positivity
  have hcell_tend : ∀ α,
      Tendsto (fun n ↦ ⨆ p : ι, |(μ n p).real (cell α) - (ν p).real (cell α)|) atTop (𝓝 0) :=
    fun α ↦ tendsto_rect_of_multivariateCdf h (fun i ↦ ht_mono (α i))
      (fun i p ↦ by by_contra hne; exact ht_notB _ ⟨p, i, pos_iff_ne_zero.mpr hne⟩)
      (fun i p ↦ by by_contra hne; exact ht_notB _ ⟨p, i, pos_iff_ne_zero.mpr hne⟩)
  have hf_int : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ],
      Integrable f ρ := fun ρ _ ↦ hf_cont.integrable_of_hasCompactSupport hf_supp
  have hf₁_int : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ],
      Integrable f₁ ρ := fun ρ _ ↦
    integrable_finsetSum Finset.univ fun α _ ↦ (integrable_const _).indicator (hcell_meas α)
  have hf₁_eq : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ],
      ∫ y, f₁ y ∂ρ = ∑ α, c α * ρ.real (cell α) := fun ρ _ ↦ by
    dsimp [f₁]; rw [integral_finsetSum _ fun α _ ↦ (integrable_const _).indicator (hcell_meas α)]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [integral_indicator (hcell_meas α), setIntegral_const, smul_eq_mul, mul_comm]
  let S : ℕ → ℝ := fun n ↦ ∑ α, |c α| * ⨆ p : ι, |(μ n p).real (cell α) - (ν p).real (cell α)|
  have hS_tend : Tendsto S atTop (𝓝 0) := by
    simpa [S] using tendsto_finsetSum Finset.univ fun α _ ↦ tendsto_const_nhds.mul (hcell_tend α)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hS_tend) (ε / 3) (by positivity)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (iSup_nonneg_of_nonneg fun _ ↦ abs_nonneg _)]
  have hsum_n : S n < ε / 3 := by
    have h0 : 0 ≤ S n := Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (abs_nonneg _) (iSup_nonneg_of_nonneg fun _ ↦ abs_nonneg _)
    simpa [Real.dist_eq, abs_of_nonneg h0] using hN₀ n hn
  have hdiff_approx : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ],
      |∫ y, f y ∂ρ - ∫ y, f₁ y ∂ρ| ≤ ε / 3 := fun ρ _ ↦ by
    rw [← integral_sub (hf_int ρ) (hf₁_int ρ)]
    calc |∫ y, (f y - f₁ y) ∂ρ| = ‖∫ y, (f y - f₁ y) ∂ρ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ y, ‖f y - f₁ y‖ ∂ρ := norm_integral_le_integral_norm _
      _ ≤ ∫ _y, ε / 3 ∂ρ :=
        integral_mono ((hf_int ρ).sub (hf₁_int ρ)).norm (integrable_const _)
          fun y ↦ (hf_approx y).le
      _ = ε / 3 := by simp
  have hpt_le : ∀ p : ι, |∫ x, f x ∂(μ n p) - ∫ x, f x ∂(ν p)| ≤ 2 * ε / 3 + S n := fun p ↦ by
    have hf₁_diff : |∫ y, f₁ y ∂(μ n p) - ∫ y, f₁ y ∂(ν p)| ≤ S n := by
      rw [hf₁_eq (μ n p), hf₁_eq (ν p), ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (le_ciSup (bddAbove_abs_probReal_sub (μ n) ν (cell α)) p) (abs_nonneg _)
    have htri := abs_sub_le_three (∫ y, f y ∂(μ n p)) (∫ y, f₁ y ∂(μ n p))
      (∫ y, f₁ y ∂(ν p)) (∫ y, f y ∂(ν p))
    rw [abs_sub_comm (∫ y, f₁ y ∂(ν p)) (∫ y, f y ∂(ν p))] at htri
    linarith [hdiff_approx (μ n p), hdiff_approx (ν p), hf₁_diff]
  exact iSup_lt_of_forall_le hε ⟨_, by linarith, hpt_le⟩

end PortmanteauBridges

/-! ### Uniform-over-dimension Portmanteau theorem -/

section PortmanteauTheorem

/-- **Uniform-over-dimension Portmanteau theorem**: for a countable index type `ι` and a family
`ν : ι → Measure (EuclideanSpace ℝ (Fin d))` of probability measures that is relatively compact in
total variation, the six standard modes of uniform-over-`ι` convergence of `μ n p` to `ν p` are
equivalent. -/
theorem portmanteau_tfae {ι : Type*} [Countable ι] {d : ℕ}
    {μ : ℕ → ι → Measure (EuclideanSpace ℝ (Fin d))}
    {ν : ι → Measure (EuclideanSpace ℝ (Fin d))}
    [∀ n p, IsProbabilityMeasure (μ n p)] [∀ p, IsProbabilityMeasure (ν p)]
    (hν : IsTVRelativelyCompact ν) :
    List.TFAE [
      TendstoUniformlyInDistribution μ ν,
      ∀ f : EuclideanSpace ℝ (Fin d) →ᵇ ℝ, UniformContinuous f →
        Tendsto (fun n ↦ ⨆ p : ι, |∫ x, f x ∂(μ n p) - ∫ x, f x ∂(ν p)|) atTop (𝓝 0),
      ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun n ↦ ⨆ p : ι, |∫ x, f x ∂(μ n p) - ∫ x, f x ∂(ν p)|) atTop (𝓝 0),
      ∀ (f : EuclideanSpace ℝ (Fin d) →ᵇ ℝ) (K : ℝ≥0), LipschitzWith K f →
        Tendsto (fun n ↦ ⨆ p : ι, |∫ x, f x ∂(μ n p) - ∫ x, f x ∂(ν p)|) atTop (𝓝 0),
      ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A → (∀ p : ι, ν p (frontier A) = 0) →
        Tendsto (fun n ↦ ⨆ p : ι, |(μ n p).real A - (ν p).real A|) atTop (𝓝 0),
      ∀ x : EuclideanSpace ℝ (Fin d), (∀ p : ι, ContinuousAt (multivariateCdf (ν p)) x) →
        Tendsto (fun n ↦ ⨆ p : ι, |multivariateCdf (μ n p) x - multivariateCdf (ν p) x|)
          atTop (𝓝 0)
    ] := by
  tfae_have 1 → 2 := fun h f _ ↦ by rw [tendstoUniformlyInDistribution_def] at h; exact h f
  tfae_have 2 → 3 := tendsto_compactSupport_of_uniformContinuous
  tfae_have 3 → 1 :=
    tendstoUniformlyInDistribution_of_compactSupport_of_isTight hν.isTightFamilyMeasures
  tfae_have 1 → 4 := fun h f _ _ ↦ by rw [tendstoUniformlyInDistribution_def] at h; exact h f
  tfae_have 4 → 5 := tendsto_continuitySet_of_lipschitz hν
  tfae_have 5 → 1 := tendstoUniformlyInDistribution_of_continuitySet
  tfae_have 5 → 6 := tendsto_multivariateCdf_of_continuitySet
  tfae_have 6 → 3 := tendsto_compactSupport_of_multivariateCdf
  tfae_finish

end PortmanteauTheorem

/-! ### Non-vacuity witnesses -/

section NonVacuity

private example :
    ∃ (μ : ℕ → ℕ → Measure (EuclideanSpace ℝ (Fin 2)))
      (ν : ℕ → Measure (EuclideanSpace ℝ (Fin 2))),
      (∀ n p, IsProbabilityMeasure (μ n p)) ∧ (∀ p, IsProbabilityMeasure (ν p)) ∧
      IsTVRelativelyCompact ν ∧ TendstoUniformlyInDistribution μ ν ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), (∀ p : ℕ, ContinuousAt (multivariateCdf (ν p)) x) →
        Tendsto (fun n ↦ ⨆ p : ℕ, |multivariateCdf (μ n p) x - multivariateCdf (ν p) x|)
          atTop (𝓝 0)) := by
  let ρ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac 0
  have htv : IsTVRelativelyCompact (fun _ : ℕ ↦ ρ) := isTVRelativelyCompact_const ρ
  have ht : TendstoUniformlyInDistribution (fun _ _ : ℕ ↦ ρ) (fun _ : ℕ ↦ ρ) := by
    rw [tendstoUniformlyInDistribution_def]; intro f; simp
  exact ⟨fun _ _ ↦ ρ, fun _ ↦ ρ, fun _ _ ↦ inferInstance, fun _ ↦ inferInstance, htv, ht,
    ((portmanteau_tfae (μ := fun _ _ : ℕ ↦ ρ) (ν := fun _ : ℕ ↦ ρ) htv).out 1 6).mp ht⟩

private example :
    ∃ (μ : ℕ → ℕ → Measure (ℝ × ℝ)) (ν : ℕ → Measure (ℝ × ℝ)),
      (∀ n p, IsProbabilityMeasure (μ n p)) ∧ (∀ p, IsProbabilityMeasure (ν p)) ∧
      IsTightFamilyMeasures ν ∧ TendstoUniformlyInDistribution μ ν := by
  let ρ : Measure ℝ := Measure.dirac 0
  let ν : ℕ → Measure (ℝ × ℝ) := fun p ↦ ρ.prod (Measure.dirac ((1 : ℝ) / ((p + 1 : ℕ) : ℝ)))
  have hν_tight : IsTightFamilyMeasures ν :=
    (isTVRelativelyCompact_const ρ).isTightFamilyMeasures.prod_dirac_of_bdd
      ⟨1, fun p ↦ by
        have hp : (1 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos p
        rw [abs_of_nonneg (by positivity)]; exact div_le_one_of_le₀ hp (by positivity)⟩
  refine ⟨fun _ p ↦ ν p, ν, fun _ _ ↦ inferInstance, fun _ ↦ inferInstance, hν_tight, ?_⟩
  exact tendstoUniformlyInDistribution_of_uniformContinuous_of_isTight hν_tight fun f _ ↦ by simp

end NonVacuity

end Papers.arxiv_2403_16328
