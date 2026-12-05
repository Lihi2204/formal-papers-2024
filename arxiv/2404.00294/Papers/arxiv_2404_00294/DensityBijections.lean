module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lasse Leskelä, "Information Divergences and
   Likelihood Ratios of Poisson Processes and Point Patterns", arXiv:2404.00294 (v2),
   https://arxiv.org/abs/2404.00294, DOI: https://doi.org/10.1109/tit.2024.3472448. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Divergence

import PaperLib.InformationTheory.Renyi.DataProcessing
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Density Characterizations, Sigma-Finite Partitions, Pratt DCT, and Comap Bijections

Measure-theoretic density characterizations (`Measure.withDensity`), countable finite-mass
partitions of $\sigma$-finite measures, Pratt's dominated convergence theorem and its
probability-space counterexample without dominating-integral convergence, and
`MeasurableSpace.comap` isometric pushforward identities for Lasse Leskelä, *"Information
divergences and likelihood ratios of Poisson processes and point patterns"*
(`MemoWithLeftovers-v2.01-clean.tex`, `arXiv:2404.00294v2`,
Appendix A).

## Main declarations

* **Density characterizations (`withDensity`)**: `withDensity_apply_eq_zero_set`,
  `withDensity_measure_eq_zero_iff`, `withDensity_absolutelyContinuous_iff_measure_zero_set`,
  `withDensity_absolutelyContinuous_iff_ref_null`, `withDensity_mutuallySingular_iff_ref_null`,
  `withDensity_mutuallySingular_iff_measure_pos_set`,
  `withDensity_mutuallySingular_iff_measure_pos_set_right`,
  `withDensity_coe_apply_eq_zero_set`, `withDensity_coe_absolutelyContinuous_iff_ref_null`,
  `withDensity_coe_mutuallySingular_iff_ref_null`.
* **$\sigma$-finite partitions & Pratt DCT**:
  `exists_measurable_partition_measure_lt_top`,
  `integral_abs_le_sSup_of_dominated_tendsto_bddAbove`,
  `tendsto_integral_of_dominated_tendsto_bddAbove`,
  `exists_prob_counterexample_dominated_tendsto_bddAbove`,
  `not_forall_tendsto_integral_of_dominated_tendsto_bddAbove`.
* **Measurable bijections & `MeasurableSpace.comap` bridge**:
  `renyiDiv_map_of_bijective_measurable_inv`, `measure_eq_iff_map_eq_of_comap`,
  `absolutelyContinuous_map_iff_of_comap`, `mutuallySingular_map_iff_of_comap`,
  `withDensity_comp_of_comap`, `rnDeriv_comp_of_comap`, `renyiDiv_map_of_comap`,
  `klDiv_map_of_comap`, `ehellingerSq_map_of_comap`.

## Source correspondence

In `MemoWithLeftovers-v2.01-clean.tex` (`arXiv:2404.00294v2`):
* `\label{the:Density}` (Lemma A.1, `lines 2687–2744`): `withDensity_apply_eq_zero_set`,
  `withDensity_measure_eq_zero_iff`, `withDensity_absolutelyContinuous_iff_measure_zero_set`,
  `withDensity_absolutelyContinuous_iff_ref_null`, `withDensity_mutuallySingular_iff_ref_null`,
  `withDensity_mutuallySingular_iff_measure_pos_set`,
  `withDensity_mutuallySingular_iff_measure_pos_set_right`.
* `\label{the:SigmaFinitePartition}` (Lemma A.2, `lines 2748–2758`):
  `exists_measurable_partition_measure_lt_top`.
* `\label{the:DOM}` (Lemma A.3, `lines 2764–2781`):
  `integral_abs_le_sSup_of_dominated_tendsto_bddAbove`,
  `tendsto_integral_of_dominated_tendsto_bddAbove`,
  `exists_prob_counterexample_dominated_tendsto_bddAbove`,
  `not_forall_tendsto_integral_of_dominated_tendsto_bddAbove`.
* `\label{the:RenyiBijection}` (Lemma A.4, `lines 2785–2817`) & comap bridges:
  `renyiDiv_map_of_bijective_measurable_inv`, `measure_eq_iff_map_eq_of_comap`,
  `absolutelyContinuous_map_iff_of_comap`, `mutuallySingular_map_iff_of_comap`,
  `withDensity_comp_of_comap`, `rnDeriv_comp_of_comap`, `renyiDiv_map_of_comap`,
  `klDiv_map_of_comap`, `ehellingerSq_map_of_comap`.

## Formalization notes

* **Appendix A.2, Lemma A.3 (`\label{the:DOM}`, lines 2764–2781 of `arXiv:2404.00294v2`)**: The
  source states that if $f_n \to f$, $g_n \to g$, $|f_n| \le g_n$, and
  $\sup_n \int_S g_n \, d\mu < \infty$, then $\int_S f_n \, d\mu \to \int_S f \, d\mu$ and
  $\int_S |f| \, d\mu \le \sup_n \int_S g_n \, d\mu$, citing Kallenberg [Theorem 1.21,
  *Foundations of Modern Probability*, 2002]. While the Fatou bound
  $\int_S |f| \, d\mu \le \sup_n \int_S g_n \, d\mu$ holds unconditionally
  (`integral_abs_le_sSup_of_dominated_tendsto_bddAbove`), Kallenberg's Theorem 1.21 includes the
  hypothesis $\int_S g_n \, d\mu \to \int_S g \, d\mu$: on $S = \mathbb{N}$ equipped with the
  probability measure $\mathrm{Poi}(1)$, taking
  $f_n = g_n = e \cdot n! \cdot \mathbf{1}_{\{n\}}$ and $f = g = 0$ satisfies every stated
  hypothesis with $\int g_n \, d\mu = 1$ for all $n$, while
  $\int f_n \, d\mu = 1 \not\to 0 = \int f \, d\mu$
  (`exists_prob_counterexample_dominated_tendsto_bddAbove`). Both this probability-space witness
  and the repaired Pratt / Kallenberg Theorem 1.21 statement
  `tendsto_integral_of_dominated_tendsto_bddAbove` are formalized below.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_00294

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal NNReal Topology Nat


/-! ### 1. Density characterizations for `Measure.withDensity` -/

section WithDensityCharacterizations

variable {S : Type*} [MeasurableSpace S]

/-- A weighted measure `ν.withDensity f` assigns zero mass to `{x | f x = 0}` for measurable `f`. -/
theorem withDensity_apply_eq_zero_set {ν : Measure S} {f : S → ℝ≥0∞} (hf : Measurable f) :
    ν.withDensity f {x | f x = 0} = 0 := by
  have hZ : MeasurableSet {x : S | f x = 0} := measurableSet_eq_fun hf measurable_const
  rw [withDensity_apply _ hZ, setLIntegral_eq_zero_iff hZ hf]
  exact Eventually.of_forall fun _ hx ↦ hx

/-- For measurable `f : S → ℝ≥0∞` and measurable `B`, `ν.withDensity f B = 0` holds iff
`ν ({x | 0 < f x} ∩ B) = 0`. -/
theorem withDensity_measure_eq_zero_iff {ν : Measure S} {f : S → ℝ≥0∞} (hf : Measurable f)
    {B : Set S} (hB : MeasurableSet B) :
    ν.withDensity f B = 0 ↔ ν ({x | 0 < f x} ∩ B) = 0 := by
  rw [withDensity_apply _ hB, setLIntegral_eq_zero_iff hB hf, ae_iff]
  have hset : {x : S | ¬(x ∈ B → f x = 0)} = {x : S | 0 < f x} ∩ B := by
    ext x; simp [pos_iff_ne_zero, and_comm]
  rw [hset]

/-- `ν.withDensity f ≪ ν.withDensity g` holds iff `ν.withDensity f {x | g x = 0} = 0`. -/
theorem withDensity_absolutelyContinuous_iff_measure_zero_set {ν : Measure S} {f g : S → ℝ≥0∞}
    (hg : Measurable g) :
    ν.withDensity f ≪ ν.withDensity g ↔ ν.withDensity f {x | g x = 0} = 0 := by
  refine ⟨fun h ↦ h (withDensity_apply_eq_zero_set hg), fun h0 ↦ ?_⟩
  refine Measure.AbsolutelyContinuous.mk fun B hB hgB ↦ ?_
  have hf_pos : ν.withDensity f ({x | 0 < g x} ∩ B) = 0 :=
    withDensity_absolutelyContinuous ν f ((withDensity_measure_eq_zero_iff hg hB).1 hgB)
  have hf_zero : ν.withDensity f ({x | g x = 0} ∩ B) = 0 :=
    measure_mono_null inter_subset_left h0
  have hcov : B ⊆ ({x | 0 < g x} ∩ B) ∪ ({x | g x = 0} ∩ B) := fun x hxB ↦
    (eq_or_ne (g x) 0).elim (fun hgx ↦ Or.inr ⟨hgx, hxB⟩)
      (fun hgx ↦ Or.inl ⟨pos_iff_ne_zero.2 hgx, hxB⟩)
  exact measure_mono_null hcov (measure_union_null hf_pos hf_zero)

/-- For measurable `f, g`, `ν.withDensity f ≪ ν.withDensity g` iff
`ν {x | 0 < f x ∧ g x = 0} = 0`. -/
theorem withDensity_absolutelyContinuous_iff_ref_null {ν : Measure S} {f g : S → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    ν.withDensity f ≪ ν.withDensity g ↔ ν {x | 0 < f x ∧ g x = 0} = 0 := by
  rw [withDensity_absolutelyContinuous_iff_measure_zero_set hg,
    withDensity_measure_eq_zero_iff hf (measurableSet_eq_fun hg measurable_const)]
  rfl

/-- For measurable `f, g`, `ν.withDensity f ⟂ₘ ν.withDensity g` iff
`ν {x | 0 < f x ∧ 0 < g x} = 0`. -/
theorem withDensity_mutuallySingular_iff_ref_null {ν : Measure S} {f g : S → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    ν.withDensity f ⟂ₘ ν.withDensity g ↔ ν {x | 0 < f x ∧ 0 < g x} = 0 := by
  refine ⟨fun ⟨B, hB, hfB, hgBc⟩ ↦ ?_, fun h0 ↦ ?_⟩
  · have h1 := (withDensity_measure_eq_zero_iff hf hB).1 hfB
    have h2 := (withDensity_measure_eq_zero_iff hg hB.compl).1 hgBc
    have hsub : {x : S | 0 < f x ∧ 0 < g x} ⊆ ({x | 0 < f x} ∩ B) ∪ ({x | 0 < g x} ∩ Bᶜ) :=
      fun x ⟨hfx, hgx⟩ ↦ by by_cases hxB : x ∈ B; exacts [Or.inl ⟨hfx, hxB⟩, Or.inr ⟨hgx, hxB⟩]
    exact measure_mono_null hsub (measure_union_null h1 h2)
  · have hZ : MeasurableSet {x : S | f x = 0} := measurableSet_eq_fun hf measurable_const
    refine ⟨{x | f x = 0}, hZ, withDensity_apply_eq_zero_set hf, ?_⟩
    rw [withDensity_measure_eq_zero_iff hg hZ.compl]
    have hset : {x : S | 0 < g x} ∩ {x : S | f x = 0}ᶜ = {x : S | 0 < f x ∧ 0 < g x} := by
      ext x; simp [pos_iff_ne_zero, and_comm]
    rw [hset, h0]

/-- `ν.withDensity f ⟂ₘ ν.withDensity g` holds iff `ν.withDensity f {x | 0 < g x} = 0`. -/
theorem withDensity_mutuallySingular_iff_measure_pos_set {ν : Measure S} {f g : S → ℝ≥0∞}
    (hg : Measurable g) :
    ν.withDensity f ⟂ₘ ν.withDensity g ↔ ν.withDensity f {x | 0 < g x} = 0 := by
  refine ⟨fun ⟨B, hB, hfB, hgBc⟩ ↦ ?_, fun h0 ↦ ?_⟩
  · have hfBc : ν.withDensity f ({x | 0 < g x} ∩ Bᶜ) = 0 :=
      withDensity_absolutelyContinuous ν f ((withDensity_measure_eq_zero_iff hg hB.compl).1 hgBc)
    have hfB' : ν.withDensity f ({x | 0 < g x} ∩ B) = 0 := measure_mono_null inter_subset_right hfB
    have hcov : {x : S | 0 < g x} ⊆ ({x | 0 < g x} ∩ B) ∪ ({x | 0 < g x} ∩ Bᶜ) := fun x hx ↦ by
      by_cases hxB : x ∈ B; exacts [Or.inl ⟨hx, hxB⟩, Or.inr ⟨hx, hxB⟩]
    exact measure_mono_null hcov (measure_union_null hfB' hfBc)
  · refine ⟨{x | 0 < g x}, measurableSet_lt measurable_const hg, h0, ?_⟩
    have hcompl : ({x : S | 0 < g x})ᶜ = {x : S | g x = 0} := by ext x; simp [pos_iff_ne_zero]
    rw [hcompl]
    exact withDensity_apply_eq_zero_set hg

/-- Symmetric form: `ν.withDensity f ⟂ₘ ν.withDensity g` iff `ν.withDensity g {x | 0 < f x} = 0`. -/
theorem withDensity_mutuallySingular_iff_measure_pos_set_right {ν : Measure S} {f g : S → ℝ≥0∞}
    (hf : Measurable f) :
    ν.withDensity f ⟂ₘ ν.withDensity g ↔ ν.withDensity g {x | 0 < f x} = 0 :=
  ⟨fun h ↦ (withDensity_mutuallySingular_iff_measure_pos_set hf).1 h.symm,
    fun h ↦ ((withDensity_mutuallySingular_iff_measure_pos_set hf).2 h).symm⟩

/-- `ℝ≥0`-density specialization: `ν.withDensity (fun x ↦ (f x : ℝ≥0∞)) {x | f x = 0} = 0`. -/
theorem withDensity_coe_apply_eq_zero_set {ν : Measure S} {f : S → ℝ≥0} (hf : Measurable f) :
    ν.withDensity (fun x ↦ (f x : ℝ≥0∞)) {x | f x = 0} = 0 := by
  simpa using withDensity_apply_eq_zero_set (ν := ν) hf.coe_nnreal_ennreal

/-- `ℝ≥0`-density specialization of `withDensity_absolutelyContinuous_iff_ref_null`. -/
theorem withDensity_coe_absolutelyContinuous_iff_ref_null {ν : Measure S} {f g : S → ℝ≥0}
    (hf : Measurable f) (hg : Measurable g) :
    ν.withDensity (fun x ↦ (f x : ℝ≥0∞)) ≪ ν.withDensity (fun x ↦ (g x : ℝ≥0∞)) ↔
      ν {x | 0 < f x ∧ g x = 0} = 0 := by
  simpa using withDensity_absolutelyContinuous_iff_ref_null (ν := ν)
    hf.coe_nnreal_ennreal hg.coe_nnreal_ennreal

/-- `ℝ≥0`-density specialization of `withDensity_mutuallySingular_iff_ref_null`. -/
theorem withDensity_coe_mutuallySingular_iff_ref_null {ν : Measure S} {f g : S → ℝ≥0}
    (hf : Measurable f) (hg : Measurable g) :
    ν.withDensity (fun x ↦ (f x : ℝ≥0∞)) ⟂ₘ ν.withDensity (fun x ↦ (g x : ℝ≥0∞)) ↔
      ν {x | 0 < f x ∧ 0 < g x} = 0 := by
  simpa using withDensity_mutuallySingular_iff_ref_null (ν := ν)
    hf.coe_nnreal_ennreal hg.coe_nnreal_ennreal
end WithDensityCharacterizations

/-! ### 2. Countable finite-measure partitions and generalized dominated convergence -/

section PartitionAndDominatedConvergence

/-- Every $\sigma$-finite measure `ν` on `S` admits a countable measurable partition `Sseq` of
`Set.univ` with `ν (Sseq n) < ∞` for all `n`. -/
theorem exists_measurable_partition_measure_lt_top {S : Type*} [MeasurableSpace S]
    (ν : Measure S) [SigmaFinite ν] :
    ∃ Sseq : ℕ → Set S,
      (∀ n, MeasurableSet (Sseq n)) ∧ Pairwise (Function.onFun Disjoint Sseq) ∧
      (⋃ n, Sseq n) = Set.univ ∧ ∀ n, ν (Sseq n) < ∞ :=
  ⟨disjointed (spanningSets ν), MeasurableSet.disjointed (measurableSet_spanningSets ν),
    disjoint_disjointed (spanningSets ν),
    (iUnion_disjointed (f := spanningSets ν)).trans (iUnion_spanningSets ν),
    fun n ↦ (measure_mono (disjointed_subset (spanningSets ν) n)).trans_lt
      (measure_spanningSets_lt_top ν n)⟩

private lemma integrable_and_le_of_nonneg_tendsto_bddAbove {S : Type*} [MeasurableSpace S]
    {μ : Measure S} {g : S → ℝ} {gseq : ℕ → S → ℝ}
    (hgseq : ∀ n, Measurable (gseq n)) (hnonneg : ∀ n x, 0 ≤ gseq n x)
    (hg : ∀ x, Tendsto (fun n ↦ gseq n x) atTop (𝓝 (g x)))
    (hg_int : ∀ n, Integrable (gseq n) μ)
    (hbdd : BddAbove (Set.range fun n ↦ ∫ x, gseq n x ∂μ)) :
    Integrable g μ ∧ ∫ x, g x ∂μ ≤ sSup (Set.range fun n ↦ ∫ x, gseq n x ∂μ) := by
  let M : ℝ := sSup (Set.range fun n ↦ ∫ x, gseq n x ∂μ)
  have hg_meas : Measurable g := measurable_of_tendsto_metrizable hgseq (tendsto_pi_nhds.2 hg)
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ ge_of_tendsto' (hg x) (fun n ↦ hnonneg n x)
  have hM_nn : 0 ≤ M := (integral_nonneg (hnonneg 0)).trans (le_csSup hbdd (Set.mem_range_self 0))
  have hliminf : ∀ x, ENNReal.ofReal (g x) = liminf (fun n ↦ ENNReal.ofReal (gseq n x)) atTop :=
    fun x ↦ (((ENNReal.continuous_ofReal.tendsto _).comp (hg x)).liminf_eq).symm
  have hfatou : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ENNReal.ofReal M :=
    (lintegral_congr hliminf).trans_le <|
      (lintegral_liminf_le fun n ↦ (hgseq n).ennreal_ofReal).trans <|
        liminf_le_of_frequently_le' ((Eventually.of_forall fun n ↦ by
          rw [← ofReal_integral_eq_lintegral_ofReal (hg_int n) (Eventually.of_forall (hnonneg n))]
          exact ENNReal.ofReal_le_ofReal (le_csSup hbdd (Set.mem_range_self n))).frequently)
  have hg_fin : HasFiniteIntegral g μ := by
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg_nn)]
    exact hfatou.trans_lt ENNReal.ofReal_lt_top
  have hg_integrable : Integrable g μ := ⟨hg_meas.aestronglyMeasurable, hg_fin⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hg_integrable (Eventually.of_forall hg_nn)] at hfatou
  exact ⟨hg_integrable, (ENNReal.ofReal_le_ofReal_iff hM_nn).1 hfatou⟩

/-- **Unconditional Fatou integrability and norm bound**: if measurable sequences `fseq, gseq`
converge pointwise to `f, g` with `|fseq n x| ≤ gseq n x`, each `gseq n` is `μ`-integrable, and
`∫ x, gseq n x ∂μ` is bounded above, then both `f` and `g` are `μ`-integrable and
`∫ x, |f x| ∂μ ≤ sSup (Set.range fun n ↦ ∫ x, gseq n x ∂μ)`. -/
theorem integral_abs_le_sSup_of_dominated_tendsto_bddAbove {S : Type*} [MeasurableSpace S]
    {μ : Measure S} {f g : S → ℝ} {fseq gseq : ℕ → S → ℝ}
    (hfseq : ∀ n, Measurable (fseq n)) (hgseq : ∀ n, Measurable (gseq n))
    (hf : ∀ x, Tendsto (fun n ↦ fseq n x) atTop (𝓝 (f x)))
    (hg : ∀ x, Tendsto (fun n ↦ gseq n x) atTop (𝓝 (g x)))
    (hdom : ∀ n x, |fseq n x| ≤ gseq n x) (hg_int : ∀ n, Integrable (gseq n) μ)
    (hbdd : BddAbove (Set.range fun n ↦ ∫ x, gseq n x ∂μ)) :
    Integrable f μ ∧ Integrable g μ ∧
      ∫ x, |f x| ∂μ ≤ sSup (Set.range fun n ↦ ∫ x, gseq n x ∂μ) := by
  obtain ⟨hg_lim_int, hg_le⟩ := integrable_and_le_of_nonneg_tendsto_bddAbove hgseq
    (fun n x ↦ (abs_nonneg _).trans (hdom n x)) hg hg_int hbdd
  have hf_meas : Measurable f := measurable_of_tendsto_metrizable hfseq (tendsto_pi_nhds.2 hf)
  have hf_le_g : ∀ x, |f x| ≤ g x := fun x ↦
    le_of_tendsto_of_tendsto ((continuous_abs.tendsto _).comp (hf x)) (hg x)
      (Eventually.of_forall fun n ↦ hdom n x)
  have hf_lim_int : Integrable f μ :=
    hg_lim_int.mono' hf_meas.aestronglyMeasurable (Eventually.of_forall hf_le_g)
  exact ⟨hf_lim_int, hg_lim_int, (integral_mono hf_lim_int.abs hg_lim_int hf_le_g).trans hg_le⟩

/-- **Generalized Lebesgue Dominated Convergence Theorem (Pratt–Kallenberg dominated convergence
theorem)**: let `fseq, gseq : ℕ → S → ℝ` be measurable sequences converging pointwise to
`f, g : S → ℝ` with `|fseq n x| ≤ gseq n x`, each `gseq n` `μ`-integrable,
`∫ x, gseq n x ∂μ` bounded above, and `∫ x, gseq n x ∂μ → ∫ x, g x ∂μ`. Then
`∫ x, fseq n x ∂μ → ∫ x, f x ∂μ` and
`∫ x, |f x| ∂μ ≤ sSup (Set.range fun n ↦ ∫ x, gseq n x ∂μ)`. -/
theorem tendsto_integral_of_dominated_tendsto_bddAbove {S : Type*} [MeasurableSpace S]
    {μ : Measure S} {f g : S → ℝ} {fseq gseq : ℕ → S → ℝ}
    (hfseq : ∀ n, Measurable (fseq n)) (hgseq : ∀ n, Measurable (gseq n))
    (hf : ∀ x, Tendsto (fun n ↦ fseq n x) atTop (𝓝 (f x)))
    (hg : ∀ x, Tendsto (fun n ↦ gseq n x) atTop (𝓝 (g x)))
    (hdom : ∀ n x, |fseq n x| ≤ gseq n x) (hg_int : ∀ n, Integrable (gseq n) μ)
    (hbdd : BddAbove (Set.range fun n ↦ ∫ x, gseq n x ∂μ))
    (hg_int_lim : Tendsto (fun n ↦ ∫ x, gseq n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ))) :
    Tendsto (fun n ↦ ∫ x, fseq n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) ∧
      ∫ x, |f x| ∂μ ≤ sSup (Set.range fun n ↦ ∫ x, gseq n x ∂μ) := by
  obtain ⟨hf_lim_int, hg_lim_int, habs_le⟩ :=
    integral_abs_le_sSup_of_dominated_tendsto_bddAbove hfseq hgseq hf hg hdom hg_int hbdd
  refine ⟨?_, habs_le⟩
  have hf_meas : Measurable f := measurable_of_tendsto_metrizable hfseq (tendsto_pi_nhds.2 hf)
  have hg_meas : Measurable g := measurable_of_tendsto_metrizable hgseq (tendsto_pi_nhds.2 hg)
  have hf_int : ∀ n, Integrable (fseq n) μ := fun n ↦
    (hg_int n).mono' (hfseq n).aestronglyMeasurable (Eventually.of_forall fun x ↦ hdom n x)
  have hf_le_g : ∀ x, |f x| ≤ g x := fun x ↦
    le_of_tendsto_of_tendsto ((continuous_abs.tendsto _).comp (hf x)) (hg x)
      (Eventually.of_forall fun n ↦ hdom n x)
  let hseq : ℕ → S → ℝ := fun n x ↦ gseq n x + g x - |fseq n x - f x|
  have hh_meas : ∀ n, Measurable (hseq n) := fun n ↦
    ((hgseq n).add hg_meas).sub (continuous_abs.measurable.comp ((hfseq n).sub hf_meas))
  have hh_nn : ∀ n x, 0 ≤ hseq n x := fun n x ↦ by
    dsimp [hseq]; linarith [abs_sub (fseq n x) (f x), hdom n x, hf_le_g x]
  have hsum_int : ∀ n, Integrable (fun x ↦ gseq n x + g x) μ := fun n ↦ (hg_int n).add hg_lim_int
  have hdiff_int : ∀ n, Integrable (fun x ↦ |fseq n x - f x|) μ :=
    fun n ↦ ((hf_int n).sub hf_lim_int).abs
  have hh_int : ∀ n, Integrable (hseq n) μ := fun n ↦ (hsum_int n).sub (hdiff_int n)
  have hh_int_eq : ∀ n, ∫ x, hseq n x ∂μ =
      (∫ x, gseq n x ∂μ) + (∫ x, g x ∂μ) - ∫ x, |fseq n x - f x| ∂μ := fun n ↦ by
    change ∫ x, ((gseq n x + g x) - |fseq n x - f x|) ∂μ = _
    rw [integral_sub (hsum_int n) (hdiff_int n), integral_add (hg_int n) hg_lim_int]
  have hh_pt : ∀ x, Tendsto (fun n ↦ hseq n x) atTop (𝓝 (2 * g x)) := fun x ↦ by
    have h0 : Tendsto (abs ∘ fun n ↦ fseq n x - f x) atTop (𝓝 0) := by
      simpa [sub_self] using (continuous_abs.tendsto (f x - f x)).comp ((hf x).sub_const (f x))
    simpa [hseq, two_mul, Function.comp_def] using ((hg x).add_const (g x)).sub h0
  have hg2_nn : ∀ x, 0 ≤ 2 * g x := fun x ↦ by linarith [abs_nonneg (f x), hf_le_g x]
  have hfatou : ENNReal.ofReal (2 * ∫ x, g x ∂μ) ≤
      liminf (fun n ↦ ENNReal.ofReal
        ((∫ x, gseq n x ∂μ) + (∫ x, g x ∂μ) - ∫ x, |fseq n x - f x| ∂μ)) atTop := by
    rw [← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal (hg_lim_int.const_mul 2) (Eventually.of_forall hg2_nn),
      lintegral_congr fun x ↦
        (((ENNReal.continuous_ofReal.tendsto _).comp (hh_pt x)).liminf_eq).symm]
    refine (lintegral_liminf_le fun n ↦ (hh_meas n).ennreal_ofReal).trans_eq ?_
    congr 1; ext n
    rw [← ofReal_integral_eq_lintegral_ofReal (hh_int n) (Eventually.of_forall (hh_nn n)),
      hh_int_eq n]
  have hd_lim : Tendsto (fun n ↦ ∫ x, |fseq n x - f x| ∂μ) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε; by_contra! hfreq_raw
    have hfreq : ∃ᶠ n in atTop, ε ≤ ∫ x, |fseq n x - f x| ∂μ := by
      rw [Filter.frequently_atTop]; intro N
      obtain ⟨n, hnN, hdist⟩ := hfreq_raw N
      have hd_nn : 0 ≤ ∫ x, |fseq n x - f x| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hd_nn] at hdist
      exact ⟨n, hnN, hdist⟩
    have hg_ev : ∀ᶠ n in atTop, ∫ x, gseq n x ∂μ < (∫ x, g x ∂μ) + ε / 2 :=
      hg_int_lim.eventually (Iio_mem_nhds (by linarith))
    have hcomb : ∃ᶠ n in atTop,
        0 ≤ (∫ x, gseq n x ∂μ) + (∫ x, g x ∂μ) - ∫ x, |fseq n x - f x| ∂μ ∧
          (∫ x, gseq n x ∂μ) + (∫ x, g x ∂μ) - ∫ x, |fseq n x - f x| ∂μ ≤
            2 * (∫ x, g x ∂μ) - ε / 2 :=
      (hfreq.and_eventually hg_ev).mono fun n ⟨hdn, hgn⟩ ↦
        ⟨hh_int_eq n ▸ integral_nonneg (hh_nn n), by linarith⟩
    obtain ⟨n₀, hn₀_nn, hn₀_le⟩ := hcomb.exists
    have hle_liminf := liminf_le_of_frequently_le'
      (hcomb.mono fun n hn ↦ ENNReal.ofReal_le_ofReal hn.2)
    have hlt_strict : ENNReal.ofReal (2 * (∫ x, g x ∂μ) - ε / 2) <
        ENNReal.ofReal (2 * ∫ x, g x ∂μ) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
    exact lt_irrefl _ (hfatou.trans_lt (hle_liminf.trans_lt hlt_strict))
  rw [Metric.tendsto_atTop] at hd_lim ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hd_lim ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle : |∫ x, fseq n x ∂μ - ∫ x, f x ∂μ| ≤ ∫ x, |fseq n x - f x| ∂μ := by
    rw [← integral_sub (hf_int n) hf_lim_int]; exact abs_integral_le_integral_abs
  have hd_nn : 0 ≤ ∫ x, |fseq n x - f x| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
  have hNn := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hd_nn] at hNn
  rw [Real.dist_eq]
  exact hle.trans_lt hNn

/-- **Probability-space counterexample without integral convergence of the dominating sequence**:
on `ℕ` equipped with the Poisson law `poissonMeasure 1`, there exist measurable sequences
`fseq, gseq` converging pointwise everywhere to `f = g = 0` with `|fseq n x| ≤ gseq n x`,
`Integrable (gseq n) (poissonMeasure 1)`, and
`BddAbove (Set.range fun n ↦ ∫ x, gseq n x ∂poissonMeasure 1)`, yet
`¬ Tendsto (fun n ↦ ∫ x, fseq n x ∂poissonMeasure 1) atTop (𝓝 (∫ x, f x ∂poissonMeasure 1))`. -/
theorem exists_prob_counterexample_dominated_tendsto_bddAbove :
    ∃ (μ : Measure ℕ) (f g : ℕ → ℝ) (fseq gseq : ℕ → ℕ → ℝ),
      IsProbabilityMeasure μ ∧ Measurable f ∧ Measurable g ∧
      (∀ n, Measurable (fseq n)) ∧ (∀ n, Measurable (gseq n)) ∧
      (∀ x, Tendsto (fun n ↦ fseq n x) atTop (𝓝 (f x))) ∧
      (∀ x, Tendsto (fun n ↦ gseq n x) atTop (𝓝 (g x))) ∧
      (∀ n x, |fseq n x| ≤ gseq n x) ∧ (∀ n, Integrable (gseq n) μ) ∧
      BddAbove (Set.range fun n ↦ ∫ x, gseq n x ∂μ) ∧
      ¬ Tendsto (fun n ↦ ∫ x, fseq n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  let μ : Measure ℕ := poissonMeasure 1
  let w : ℕ → ℝ := fun n ↦ Real.exp (-1) / (n ! : ℝ)
  have hw_pos : ∀ n, 0 < w n := fun n ↦ by dsimp [w]; positivity
  let fseq : ℕ → ℕ → ℝ := fun n x ↦ if x = n then (w n)⁻¹ else 0
  have hfseq_pt : ∀ x, Tendsto (fun n ↦ fseq n x) atTop (𝓝 0) := fun x ↦
    tendsto_atTop_of_eventually_const (i₀ := x + 1) fun n hn ↦ by simp [fseq, Nat.ne_of_lt hn]
  have hfseq_int : ∀ n, Integrable (fseq n) μ := fun n ↦ by
    rw [integrable_poissonMeasure_iff]
    refine summable_of_ne_finset_zero (s := {n}) fun k hk ↦ ?_
    simp [fseq, show k ≠ n from fun h ↦ hk (Finset.mem_singleton.2 h)]
  have hfseq_integral : ∀ n, ∫ x, fseq n x ∂μ = 1 := fun n ↦ by
    rw [integral_poissonMeasure, tsum_eq_single n]
    · simp only [NNReal.coe_one, one_pow, mul_one, fseq, ↓reduceIte, smul_eq_mul]
      exact mul_inv_cancel₀ (hw_pos n).ne'
    · intro k hkn; simp [fseq, hkn]
  refine ⟨μ, 0, 0, fseq, fseq, inferInstance, measurable_const, measurable_const,
    fun _ ↦ .of_discrete, fun _ ↦ .of_discrete, hfseq_pt, hfseq_pt,
    fun n x ↦ by dsimp [fseq]; split_ifs; exacts [(abs_of_pos (inv_pos.2 (hw_pos n))).le, by simp],
    hfseq_int, ⟨1, by rintro _ ⟨n, rfl⟩; dsimp only; rw [hfseq_integral n]⟩, ?_⟩
  simp only [Pi.zero_apply, integral_zero, hfseq_integral]
  exact fun h ↦ one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

/-- Pointwise convergence of measurable sequences `fseq, gseq : ℕ → ℕ → ℝ` to measurable limits
`f, g : ℕ → ℝ` on a probability space with `|fseq n x| ≤ gseq n x`, integrability of each
`gseq n`, and boundedness above of `∫ x, gseq n x ∂μ` does not in general imply
`∫ x, fseq n x ∂μ → ∫ x, f x ∂μ` without assuming `∫ x, gseq n x ∂μ → ∫ x, g x ∂μ`. -/
theorem not_forall_tendsto_integral_of_dominated_tendsto_bddAbove :
    ¬ (∀ (μ : Measure ℕ) [IsProbabilityMeasure μ] (f g : ℕ → ℝ) (fseq gseq : ℕ → ℕ → ℝ),
      Measurable f → Measurable g → (∀ n, Measurable (fseq n)) → (∀ n, Measurable (gseq n)) →
      (∀ x, Tendsto (fun n ↦ fseq n x) atTop (𝓝 (f x))) →
      (∀ x, Tendsto (fun n ↦ gseq n x) atTop (𝓝 (g x))) →
      (∀ n x, |fseq n x| ≤ gseq n x) → (∀ n, Integrable (gseq n) μ) →
      BddAbove (Set.range fun n ↦ ∫ x, gseq n x ∂μ) →
      Tendsto (fun n ↦ ∫ x, fseq n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ))) := by
  intro hall
  obtain ⟨μ, f, g, fseq, gseq, hprob, hfm, hgm, hfs, hgs, hf, hg, hdom, hgint, hbdd, hnot⟩ :=
    exists_prob_counterexample_dominated_tendsto_bddAbove
  exact hnot (@hall μ hprob f g fseq gseq hfm hgm hfs hgs hf hg hdom hgint hbdd)
end PartitionAndDominatedConvergence

/-! ### 3. Measurable bijections and the `MeasurableSpace.comap` isometric bridge -/

section BijectionAndComapBridge

/-- **Invariance of Rényi divergence under measurable bijections with measurable inverse**: if
`g : S → T` and `h : T → S` are mutually inverse measurable maps, pushing probability measures
`P, Q` forward along `g` preserves `renyiDiv α` for every `α : ℝ≥0∞`. -/
theorem renyiDiv_map_of_bijective_measurable_inv {S T : Type*}
    [MeasurableSpace S] [MeasurableSpace T]
    {P Q : Measure S} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (α : ℝ≥0∞) {g : S → T} {h : T → S} (hg : Measurable g) (hh : Measurable h)
    (hleft : Function.LeftInverse h g) (hright : Function.RightInverse h g) :
    renyiDiv α (P.map g) (Q.map g) = renyiDiv α P Q :=
  renyiDiv_map_measurableEquiv α
    { toFun := g, invFun := h, left_inv := hleft, right_inv := hright,
      measurable_toFun := hg, measurable_invFun := hh }

variable {A B : Type*} [mA : MeasurableSpace A] [mB : MeasurableSpace B] {f : A → B}

private lemma measurable_of_comap_eq (hcomap : mA = mB.comap f) : Measurable f :=
  measurable_iff_comap_le.2 hcomap.ge

private lemma exists_measurableSet_preimage_of_comap_eq (hcomap : mA = mB.comap f) {s : Set A}
    (hs : MeasurableSet s) : ∃ t : Set B, MeasurableSet t ∧ f ⁻¹' t = s := by rwa [hcomap] at hs

private lemma isFiniteMeasure_map_of_measurable (μ : Measure A) [IsFiniteMeasure μ]
    (hf : Measurable f) : IsFiniteMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf .univ]; exact measure_lt_top μ _⟩

/-- If `mA = mB.comap f`, two measures on `A` are equal iff their pushforwards along `f` agree. -/
theorem measure_eq_iff_map_eq_of_comap {P Q : Measure A} (hcomap : mA = mB.comap f) :
    P = Q ↔ P.map f = Q.map f := by
  have hf := measurable_of_comap_eq hcomap
  refine ⟨fun h ↦ h ▸ rfl, fun h ↦ ?_⟩; ext s hs
  obtain ⟨t, ht, rfl⟩ := exists_measurableSet_preimage_of_comap_eq hcomap hs
  simpa only [Measure.map_apply hf ht] using congrArg (fun μ : Measure B ↦ μ t) h

/-- If `mA = mB.comap f`, pushforward along `f` reflects and preserves absolute continuity. -/
theorem absolutelyContinuous_map_iff_of_comap {P Q : Measure A} (hcomap : mA = mB.comap f) :
    P.map f ≪ Q.map f ↔ P ≪ Q := by
  have hf := measurable_of_comap_eq hcomap
  refine ⟨fun h ↦ Measure.AbsolutelyContinuous.mk fun s hs hQs ↦ ?_, fun h ↦ h.map hf⟩
  obtain ⟨t, ht, rfl⟩ := exists_measurableSet_preimage_of_comap_eq hcomap hs
  have hQt : Q.map f t = 0 := by rwa [Measure.map_apply hf ht]
  simpa only [Measure.map_apply hf ht] using h hQt

/-- If `mA = mB.comap f`, pushforward along `f` reflects and preserves mutual singularity. -/
theorem mutuallySingular_map_iff_of_comap {P Q : Measure A} (hcomap : mA = mB.comap f) :
    P.map f ⟂ₘ Q.map f ↔ P ⟂ₘ Q := by
  have hf := measurable_of_comap_eq hcomap
  refine ⟨fun ⟨t, ht, hPt, hQtc⟩ ↦ ⟨f ⁻¹' t, hf ht, ?_, ?_⟩, fun ⟨s, hs, hPs, hQsc⟩ ↦ ?_⟩
  · rwa [← Measure.map_apply hf ht]
  · change Q (f ⁻¹' tᶜ) = 0; rwa [← Measure.map_apply hf ht.compl]
  · obtain ⟨t, ht, rfl⟩ := exists_measurableSet_preimage_of_comap_eq hcomap hs
    exact ⟨t, ht, by rwa [Measure.map_apply hf ht],
      by rw [Measure.map_apply hf ht.compl]; exact hQsc⟩

private lemma map_withDensity_comp_of_measurable {Q : Measure A} (hf : Measurable f)
    {g : B → ℝ≥0∞} (hg : Measurable g) :
    (Q.withDensity (g ∘ f)).map f = (Q.map f).withDensity g := by
  ext t ht; rw [Measure.map_apply hf ht, withDensity_apply _ (hf ht), withDensity_apply _ ht,
    ← lintegral_indicator (hf ht), ← lintegral_indicator ht, lintegral_map (hg.indicator ht) hf]
  exact lintegral_congr fun _ ↦ Set.indicator_comp_right f

/-- If `mA = mB.comap f`, `g` is measurable, and `P.map f = (Q.map f).withDensity g`, then
`P = Q.withDensity (g ∘ f)`. -/
theorem withDensity_comp_of_comap {P Q : Measure A} (hcomap : mA = mB.comap f)
    {g : B → ℝ≥0∞} (hg : Measurable g) (hmap : P.map f = (Q.map f).withDensity g) :
    P = Q.withDensity (g ∘ f) := by
  rw [measure_eq_iff_map_eq_of_comap hcomap, hmap,
    map_withDensity_comp_of_measurable (measurable_of_comap_eq hcomap) hg]

private lemma rnDeriv_general_comp_of_comap {P Q : Measure A}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (hcomap : mA = mB.comap f) :
    P.rnDeriv Q =ᵐ[Q] ((P.map f).rnDeriv (Q.map f)) ∘ f := by
  have hf := measurable_of_comap_eq hcomap
  let P' := P.map f; let Q' := Q.map f
  have : IsFiniteMeasure P' := isFiniteMeasure_map_of_measurable P hf
  have : IsFiniteMeasure Q' := isFiniteMeasure_map_of_measurable Q hf
  let g : B → ℝ≥0∞ := P'.rnDeriv Q'
  have hg : Measurable g := Measure.measurable_rnDeriv P' Q'
  obtain ⟨T, hT, hPT, hQTc⟩ := Measure.mutuallySingular_singularPart P' Q'
  let S : Set A := f ⁻¹' T; have hS : MeasurableSet S := hf hT
  have hQSc : Q Sᶜ = 0 := by change Q (f ⁻¹' Tᶜ) = 0; rwa [← Measure.map_apply hf hT.compl]
  have hP_res : P.restrict S = Q.withDensity (g ∘ f) := by
    ext s hs; obtain ⟨t, ht, rfl⟩ := exists_measurableSet_preimage_of_comap_eq hcomap hs
    rw [Measure.restrict_apply (hf ht), ← Set.preimage_inter, ← Measure.map_apply hf (ht.inter hT)]
    change P' (t ∩ T) = Q.withDensity (g ∘ f) (f ⁻¹' t)
    conv_lhs => rw [P'.haveLebesgueDecomposition_add Q']
    rw [_root_.add_apply, measure_mono_null inter_subset_right hPT, zero_add,
      ← map_withDensity_comp_of_measurable hf hg, Measure.map_apply hf (ht.inter hT),
      Set.preimage_inter]
    have hwd_compl : Q.withDensity (g ∘ f) ((f ⁻¹' t) ∩ Sᶜ) = 0 :=
      measure_mono_null inter_subset_right (withDensity_absolutelyContinuous Q (g ∘ f) hQSc)
    have hdisj : Disjoint ((f ⁻¹' t) ∩ S) ((f ⁻¹' t) ∩ Sᶜ) :=
      disjoint_compl_right.mono inter_subset_right inter_subset_right
    conv_rhs => rw [← Set.inter_union_compl (f ⁻¹' t) S,
      measure_union hdisj ((hf ht).inter hS.compl), hwd_compl, add_zero]
  have hsing : P.restrict Sᶜ ⟂ₘ Q := ⟨S, hS, by simp [Measure.restrict_apply hS], hQSc⟩
  have hdecomp : P = P.restrict Sᶜ + Q.withDensity (g ∘ f) := by
    rw [← hP_res, add_comm, Measure.restrict_add_restrict_compl hS]
  have : IsFiniteMeasure (Q.withDensity (g ∘ f)) := hP_res ▸ inferInstance
  conv_lhs => rw [hdecomp]
  filter_upwards [Measure.rnDeriv_add (P.restrict Sᶜ) (Q.withDensity (g ∘ f)) Q,
    Measure.rnDeriv_eq_zero_of_mutuallySingular hsing Measure.AbsolutelyContinuous.rfl,
    Measure.rnDeriv_withDensity Q (hg.comp hf)] with x hadd h0 hwd
  simp [hadd, h0, hwd]; rfl

/-- If `mA = mB.comap f` and `P, Q` are finite measures on `A`, the Radon–Nikodym derivative of
`P` against `P + Q` factors almost everywhere through `f`. -/
theorem rnDeriv_comp_of_comap {P Q : Measure A} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hcomap : mA = mB.comap f) :
    P.rnDeriv (P + Q) =ᵐ[P + Q] ((P.map f).rnDeriv (P.map f + Q.map f)) ∘ f := by
  simpa only [Measure.map_add P Q (measurable_of_comap_eq hcomap)] using
    rnDeriv_general_comp_of_comap (P := P) (Q := P + Q) hcomap

private lemma hellingerIntegral_map_of_comap {P Q : Measure A}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (hcomap : mA = mB.comap f) (r : ℝ) :
    hellingerIntegral r (P.map f) (Q.map f) = hellingerIntegral r P Q := by
  have hf := measurable_of_comap_eq hcomap
  have hrn := rnDeriv_general_comp_of_comap (P := P) (Q := Q) hcomap
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [hellingerIntegral_of_neg hr, hellingerIntegral_of_neg hr]
  · rw [hellingerIntegral_zero, hellingerIntegral_zero,
      Measure.map_apply hf (measurableSet_lt measurable_const (Measure.measurable_rnDeriv _ _))]
    refine measure_congr (hrn.symm.mono fun x hx ↦ ?_)
    change (0 < (P.map f).rnDeriv (Q.map f) (f x)) ↔ (0 < P.rnDeriv Q x)
    change (P.map f).rnDeriv (Q.map f) (f x) = P.rnDeriv Q x at hx; rw [hx]
  · have hl_eq : ∫⁻ y, (P.map f).rnDeriv (Q.map f) y ^ r ∂(Q.map f) =
        ∫⁻ x, P.rnDeriv Q x ^ r ∂Q := by
      rw [lintegral_map ((Measure.measurable_rnDeriv _ _).pow_const r) hf]
      refine lintegral_congr_ae (hrn.symm.mono fun x hx ↦ ?_)
      change (P.map f).rnDeriv (Q.map f) (f x) = P.rnDeriv Q x at hx; dsimp only; rw [hx]
    rcases le_or_gt r 1 with hr1 | hr1
    · rw [hellingerIntegral_of_pos_of_le_one hr hr1, hellingerIntegral_of_pos_of_le_one hr hr1,
        hl_eq]
    · by_cases hPQ : P ≪ Q
      · rw [hellingerIntegral_of_one_lt_of_ac hr1
          ((absolutelyContinuous_map_iff_of_comap hcomap).2 hPQ),
          hellingerIntegral_of_one_lt_of_ac hr1 hPQ, hl_eq]
      · rw [hellingerIntegral_of_one_lt_of_not_ac hr1
          (mt (absolutelyContinuous_map_iff_of_comap hcomap).1 hPQ),
          hellingerIntegral_of_one_lt_of_not_ac hr1 hPQ]

private lemma maxDiv_map_of_comap {P Q : Measure A} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hcomap : mA = mB.comap f) : maxDiv (P.map f) (Q.map f) = maxDiv P Q := by
  have hf := measurable_of_comap_eq hcomap
  have : IsFiniteMeasure (P.map f) := isFiniteMeasure_map_of_measurable P hf
  have : IsFiniteMeasure (Q.map f) := isFiniteMeasure_map_of_measurable Q hf
  have hle_iff : ∀ {c : ℝ≥0∞}, c ≠ ∞ → (maxDiv (P.map f) (Q.map f) ≤ c ↔ maxDiv P Q ≤ c) := by
    intro c hc; rw [maxDiv_le_iff hc, maxDiv_le_iff hc, Measure.le_iff, Measure.le_iff]
    refine ⟨fun h s hs ↦ ?_, fun h t ht ↦ ?_⟩
    · obtain ⟨t, ht, rfl⟩ := exists_measurableSet_preimage_of_comap_eq hcomap hs
      simpa only [_root_.smul_apply, Measure.map_apply hf ht] using h t ht
    · simpa only [_root_.smul_apply, Measure.map_apply hf ht] using h (f ⁻¹' t) (hf ht)
  rcases eq_or_ne (maxDiv P Q) ∞ with htop | hfin
  · rw [htop]; by_contra hlt; have hle := (hle_iff hlt).1 le_rfl
    rw [htop, top_le_iff] at hle; exact hlt hle
  · rcases eq_or_ne (maxDiv (P.map f) (Q.map f)) ∞ with htop' | hfin'
    · exfalso; have hle := (hle_iff hfin).2 le_rfl; rw [htop', top_le_iff] at hle; exact hfin hle
    · exact le_antisymm ((hle_iff hfin).2 le_rfl) ((hle_iff hfin').1 le_rfl)

/-- **Comap isometry for Kullback–Leibler divergence**: if `mA = mB.comap f`, pushing probability
measures `P, Q` forward along `f` preserves `klDiv`. -/
theorem klDiv_map_of_comap {P Q : Measure A} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hcomap : mA = mB.comap f) : klDiv (P.map f) (Q.map f) = klDiv P Q := by
  have hf := measurable_of_comap_eq hcomap
  have : IsFiniteMeasure (P.map f) := isFiniteMeasure_map_of_measurable P hf
  have : IsFiniteMeasure (Q.map f) := isFiniteMeasure_map_of_measurable Q hf
  by_cases hPQ : P ≪ Q
  · rw [klDiv_eq_lintegral_klFun_of_ac ((absolutelyContinuous_map_iff_of_comap hcomap).2 hPQ),
      klDiv_eq_lintegral_klFun_of_ac hPQ, lintegral_map (by fun_prop) hf]
    refine lintegral_congr_ae ((rnDeriv_general_comp_of_comap (P := P) (Q := Q) hcomap).symm.mono
      fun x hx ↦ ?_)
    change (P.map f).rnDeriv (Q.map f) (f x) = P.rnDeriv Q x at hx; dsimp only; rw [hx]
  · rw [klDiv_of_not_ac (mt (absolutelyContinuous_map_iff_of_comap hcomap).1 hPQ),
      klDiv_of_not_ac hPQ]

/-- **Comap isometry for extended-order Rényi divergence**: if `mA = mB.comap f`, pushing
probability measures `P, Q` forward along `f` preserves `renyiDiv α` for every `α : ℝ≥0∞`. -/
theorem renyiDiv_map_of_comap {P Q : Measure A} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (α : ℝ≥0∞) (hcomap : mA = mB.comap f) : renyiDiv α (P.map f) (Q.map f) = renyiDiv α P Q := by
  by_cases h0 : α = 0
  · subst h0; rw [renyiDiv_zero, renyiDiv_zero, hellingerIntegral_map_of_comap hcomap 0]
  by_cases h1 : α = 1; · subst h1; rw [renyiDiv_one, renyiDiv_one, klDiv_map_of_comap hcomap]
  by_cases htop : α = ∞; · subst htop; rw [renyiDiv_top, renyiDiv_top, maxDiv_map_of_comap hcomap]
  rw [renyiDiv_of_ne h0 h1 htop, renyiDiv_of_ne h0 h1 htop,
    hellingerIntegral_map_of_comap hcomap α.toReal]

/-- **Comap isometry for squared Hellinger distance**: if `mA = mB.comap f` and `P, Q` are finite
measures on `A`, pushing forward along `f` preserves `ehellingerSq`. -/
theorem ehellingerSq_map_of_comap {P Q : Measure A} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hcomap : mA = mB.comap f) : ehellingerSq (P.map f) (Q.map f) = ehellingerSq P Q := by
  have hf := measurable_of_comap_eq hcomap
  have hP := rnDeriv_comp_of_comap (P := P) (Q := Q) hcomap
  have hQ : Q.rnDeriv (P + Q) =ᵐ[P + Q] ((Q.map f).rnDeriv (P.map f + Q.map f)) ∘ f := by
    simpa only [add_comm Q P, add_comm (Q.map f) (P.map f)] using
      rnDeriv_comp_of_comap (P := Q) (Q := P) hcomap
  rw [ehellingerSq_def, ehellingerSq_def, ← Measure.map_add P Q hf, lintegral_map (by fun_prop) hf]
  congr 1; refine lintegral_congr_ae ?_; filter_upwards [hP, hQ] with x hxP hxQ
  change P.rnDeriv (P + Q) x = (P.map f).rnDeriv (P.map f + Q.map f) (f x) at hxP
  change Q.rnDeriv (P + Q) x = (Q.map f).rnDeriv (P.map f + Q.map f) (f x) at hxQ
  rw [Measure.map_add P Q hf, hxP, hxQ]
end BijectionAndComapBridge

end Papers.arxiv_2404_00294
