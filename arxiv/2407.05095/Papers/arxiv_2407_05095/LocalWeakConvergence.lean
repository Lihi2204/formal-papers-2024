module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Schneider, "Weighted cone-volume
   measures of pseudo-cones", arXiv:2407.05095v1, https://arxiv.org/abs/2407.05095v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.PseudoCone.Integral
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Papers.arxiv_2407_05095.Defs
public import Papers.arxiv_2407_05095.Measures
public import Papers.arxiv_2407_05095.WeightedProperties
public import Papers.arxiv_2407_05095.WeakConvergence

import Mathlib.MeasureTheory.Measure.FiniteMeasureExt

/-!
# Weak Continuity and Truncation Localization of Weighted Cone-Volume Measures

Formalization of Lemmas 6 and 7 (`\label{L3.6}`, `\label{L3.7}`) from Section 4 (`\label{sec3}`)
of Rolf Schneider, *Weighted cone-volume measures of pseudo-cones* (`arXiv:2407.05095`):

- **Radon–Nikodym density & weak convergence of $V_{K_j}^\Theta$**
  (`weightedConeVolumeMeasure_eq_withDensity_weightedSurfaceAreaMeasure` and
  `tendsto_weightedConeVolumeMeasure_of_isCDetermined`, Lemma 6 / `\label{L3.6}`):
  for $K_j, K_0 \in \mathcal{K}(C, \varpi)$ with $\varpi \subset \Omega_{C^\circ}$ nonempty and
  compact, $K_j \to K_0$ implies $V_{K_j}^\Theta \xrightarrow{w} V_{K_0}^\Theta$.
- **Truncation localization & Portmanteau restriction** (`tendsto_coneTrunc_of_cap`,
  `nuPreimage_coneTrunc_eq_of_subset_interior`, and
  `tendsto_restrict_weightedConeVolumeMeasure_of_frontier_eq_zero`, Lemma 7 / `\label{L3.7}`):
  when $K_j \cap C^-(t) \to K_0 \cap C^-(t)$ and
  $\bm{x}_{K_0}(\omega) \subset \mathrm{int}\, C^-(t)$ with
  $V_{K_0}^\Theta(\partial \omega) = 0$, the restricted measures
  $V_{K_j}^\Theta \llcorner \omega \xrightarrow{w} V_{K_0}^\Theta \llcorner \omega$.

## Source correspondence

`main.tex` (Section `\label{sec3}`):
- Lemma 6 (`\label{L3.6}`): `tendsto_weightedConeVolumeMeasure_of_isCDetermined`.
- Lemma 7 (`\label{L3.7}`), `\label{3.7}`, `\label{3.8}`: `tendsto_coneTrunc_of_cap`,
  `nuPreimage_coneTrunc_eq_of_subset_interior`,
  `tendsto_restrict_weightedConeVolumeMeasure_of_frontier_eq_zero`.

## Formalization notes

- Lemma 7 (`\label{L3.7}`): when $V_{K_0}^\Theta(\partial \omega) > 0$, weak convergence holds on
  an open neighborhood $\mathrm{int}\,\varpi \supseteq \omega$ (and for
  $V_{K_j^{(\varpi)}}^\Theta$), whereas weak convergence of the sharp restriction
  $V_{K_j}^\Theta \llcorner \omega$ requires $V_{K_0}^\Theta(\partial \omega) = 0$; see
  `README.md#formalization-notes`.
-/

@[expose] public section
noncomputable section

open BoundedContinuousFunction Convex Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal Function NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2407_05095

section LocalWeakConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma inner_sphere_le_norm' (u : Metric.sphere (0 : E) 1) (y : E) : ⟪u.1, y⟫ ≤ ‖y‖ := by
  have h1 := (le_abs_self _).trans (abs_real_inner_le_norm u.1 y)
  have hu1 : ‖u.1‖ = 1 := norm_eq_of_mem_sphere u
  rwa [hu1, one_mul] at h1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma neg_norm_le_inner_sphere' (u : Metric.sphere (0 : E) 1) (y : E) :
    -‖y‖ ≤ ⟪u.1, y⟫ := by
  have h1 := (neg_le_abs _).trans (abs_real_inner_le_norm u.1 y)
  have hu1 : ‖u.1‖ = 1 := norm_eq_of_mem_sphere u
  rw [hu1, one_mul] at h1
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma nontrivial_of_isPseudoCone' {K : Set E} (hK : IsPseudoCone K) : Nontrivial E :=
  let ⟨y, hy⟩ := hK.nonempty; ⟨⟨y, 0, fun h0 ↦ hK.zero_notMem (h0 ▸ hy)⟩⟩

/-! ### Section 1: Lemma 6 (`\label{L3.6}`) — Weak convergence of $V_{K_j}^\Theta$ -/

/-- Radon–Nikodym representation (Lemma 4, `\label{L3.5}`) expressed as `Measure.withDensity`:
$V_K^\Theta = \frac{1}{n - q} \overline{h}_K \, S_{n-1}^\Theta(K, \cdot)$. -/
theorem weightedConeVolumeMeasure_eq_withDensity_weightedSurfaceAreaMeasure
    {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {K : Set E} (hK : IsCPseudoCone C K)
    {Θ : E → ℝ} {q : ℝ} (hΘ : IsWeightDensity C q Θ) :
    weightedConeVolumeMeasure C K Θ =
      (weightedSurfaceAreaMeasure C K Θ).withDensity
        (fun u : omegaDualCone C ↦
          ENNReal.ofReal ((Module.finrank ℝ E - q)⁻¹ * absPseudoSupportFun K u.1.1)) := by
  have : Nontrivial E := nontrivial_of_isPseudoCone' hK.isPseudoCone
  have hnq_pos : 0 < (Module.finrank ℝ E : ℝ) - q := sub_pos.mpr hΘ.lt_finrank
  have hcont_h : Continuous (fun u : omegaDualCone C ↦ absPseudoSupportFun K u.1.1) :=
    (continuousOn_absPseudoSupportFun hK.nonempty hK.subset).comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) fun u ↦ u.2
  ext s hs
  rw [withDensity_apply _ hs, weightedConeVolumeMeasure_eq_div_lintegral hsal hint hK hΘ hs,
    ← lintegral_const_mul _ hcont_h.measurable.ennreal_ofReal]
  exact setLIntegral_congr_fun hs fun u _ ↦
    (ENNReal.ofReal_mul (inv_nonneg.mpr hnq_pos.le)).symm

/-- Bundling a finite measure on a measurable space as `MeasureTheory.FiniteMeasure`. -/
def mkFiniteMeasure' {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (h : IsFiniteMeasure μ) : FiniteMeasure Ω := ⟨μ, h⟩

/-- **Lemma 6** (`\label{L3.6}`): if $\varpi \subset \Omega_{C^\circ}$ is nonempty and compact and
$K_j \in \mathcal{K}(C, \varpi)$ converge to $K_0 \in \mathcal{K}(C, \varpi)$, then
$V_{K_j}^\Theta \stackrel{w}{\to} V_{K_0}^\Theta$ as finite measures on $\Omega_{C^\circ}$. -/
theorem tendsto_weightedConeVolumeMeasure_of_isCDetermined
    {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {v : E} (hv : -v ∈ interior (polarCone C : Set E))
    {ϖ : Set (Metric.sphere (0 : E) 1)} (hϖ_ne : ϖ.Nonempty) (hϖ_cpt : IsCompact ϖ)
    (hϖ_sub : ϖ ⊆ omegaDualCone C)
    {Kseq : ℕ → Set E} {K₀ : Set E}
    (hKseq : ∀ j, IsCDetermined C ϖ (Kseq j)) (hK₀ : IsCDetermined C ϖ K₀)
    {Θ : E → ℝ} {q : ℝ} (hΘ : IsWeightDensity C q Θ)
    (hlim : TendstoPseudoCone C v Kseq K₀) :
    Tendsto
      (fun j ↦ mkFiniteMeasure' (weightedConeVolumeMeasure C (Kseq j) Θ)
        (isFiniteMeasure_weightedConeVolumeMeasure hsal hint (hKseq j).isCPseudoCone hΘ))
      atTop
      (nhds (mkFiniteMeasure' (weightedConeVolumeMeasure C K₀ Θ)
        (isFiniteMeasure_weightedConeVolumeMeasure hsal hint hK₀.isCPseudoCone hΘ))) := by
  have : Nontrivial E := nontrivial_of_isPseudoCone' hK₀.isCPseudoCone.isPseudoCone
  have hnq_pos : 0 < (Module.finrank ℝ E : ℝ) - q := sub_pos.mpr hΘ.lt_finrank
  rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hsupp_le_dist : ∀ {K : Set E} (hK : IsCPseudoCone C K) (u : omegaDualCone C),
      absPseudoSupportFun K u.1.1 ≤ pseudoConeDist K := by
    intro K hK u
    obtain ⟨z, hzK, hznorm, _⟩ := hK.isPseudoCone.exists_norm_eq_pseudoConeDist
    have hle_neg : absPseudoSupportFun K u.1.1 ≤ -⟪z, u.1.1⟫ := by
      rw [absPseudoSupportFun_def, pseudoSupportFun_def, neg_le]
      exact le_csSup (bddAbove_inner_image_of_mem_polarCone hK.subset
        (interior_subset u.2 : u.1.1 ∈ (polarCone C : Set E)))
        ⟨z, hzK, by simp [real_inner_comm]⟩
    calc absPseudoSupportFun K u.1.1
        ≤ -⟪z, u.1.1⟫ := hle_neg
      _ ≤ |⟪z, u.1.1⟫| := neg_le_abs _
      _ ≤ ‖z‖ * ‖(u.1.1 : E)‖ := abs_real_inner_le_norm z u.1.1
      _ = pseudoConeDist K := by rw [hznorm, mem_sphere_zero_iff_norm.mp u.1.2, mul_one]
  let h₀_bc : omegaDualCone C →ᵇ ℝ :=
    { toFun := fun u ↦ absPseudoSupportFun K₀ u.1.1
      continuous_toFun :=
        (continuousOn_absPseudoSupportFun hK₀.isCPseudoCone.nonempty
          hK₀.isCPseudoCone.subset).comp_continuous
          (continuous_subtype_val.comp continuous_subtype_val) fun u ↦ u.2
      map_bounded' := ⟨2 * pseudoConeDist K₀, fun u₁ u₂ ↦ by
        rw [Real.dist_eq, abs_le]
        have h1 := absPseudoSupportFun_pos hK₀.isCPseudoCone u₁.2
        have h2 := hsupp_le_dist hK₀.isCPseudoCone u₁
        have h3 := absPseudoSupportFun_pos hK₀.isCPseudoCone u₂.2
        have h4 := hsupp_le_dist hK₀.isCPseudoCone u₂
        constructor <;> linarith⟩ }
  have hS_lim : Tendsto
      (fun j ↦ ∫ u, (f * h₀_bc) u ∂weightedSurfaceAreaMeasure C (Kseq j) Θ)
      atTop
      (nhds (∫ u, (f * h₀_bc) u ∂weightedSurfaceAreaMeasure C K₀ Θ)) :=
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
      (tendsto_weightedSurfaceAreaMeasure_of_isCDetermined hsal hint hv hϖ_ne hϖ_cpt hϖ_sub
        hKseq hK₀ hlim hΘ) (f * h₀_bc)
  have hunif : TendstoUniformlyOn
      (fun j (u : Metric.sphere (0 : E) 1) ↦ absPseudoSupportFun (Kseq j) u.1)
      (fun u ↦ absPseudoSupportFun K₀ u.1) atTop ϖ :=
    tendstoUniformlyOn_absPseudoSupportFun hv hϖ_cpt hϖ_sub
      (fun j ↦ (hKseq j).isCPseudoCone) hK₀.isCPseudoCone hlim
  have hS_tot_lim : Tendsto
      (fun j ↦ (weightedSurfaceAreaMeasure C (Kseq j) Θ).real Set.univ)
      atTop
      (nhds ((weightedSurfaceAreaMeasure C K₀ Θ).real Set.univ)) := by
    have hweak1 := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
      (tendsto_weightedSurfaceAreaMeasure_of_isCDetermined hsal hint hv hϖ_ne hϖ_cpt hϖ_sub
        hKseq hK₀ hlim hΘ) (BoundedContinuousFunction.const _ 1)
    simp only [BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul,
      mul_one] at hweak1
    exact hweak1
  have hS_bdd : ∃ M_S : ℝ, 0 < M_S ∧
      ∀ j, (weightedSurfaceAreaMeasure C (Kseq j) Θ).real Set.univ ≤ M_S := by
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hS_tot_lim) 1 zero_lt_one)
    let M₀ : ℝ := max ((weightedSurfaceAreaMeasure C K₀ Θ).real Set.univ + 1)
      ((Finset.range (N₁ + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N₁))
        fun j ↦ (weightedSurfaceAreaMeasure C (Kseq j) Θ).real Set.univ)
    refine ⟨max M₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun j ↦ ?_⟩
    by_cases hj : j < N₁
    · exact ((Finset.le_sup' (fun k ↦ (weightedSurfaceAreaMeasure C (Kseq k) Θ).real Set.univ)
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt hj))).trans (le_max_right _ _)).trans
        (le_max_left _ _)
    · push Not at hj
      have hdist := hN₁ j hj
      rw [Real.dist_eq, abs_lt] at hdist
      exact (by linarith : (weightedSurfaceAreaMeasure C (Kseq j) Θ).real Set.univ ≤
        (weightedSurfaceAreaMeasure C K₀ Θ).real Set.univ + 1).trans
        ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨M_S, hM_S_pos, hM_S⟩ := hS_bdd
  have hdiff_lim : Tendsto
      (fun j ↦ ∫ u, f u * absPseudoSupportFun (Kseq j) u.1.1
          ∂weightedSurfaceAreaMeasure C (Kseq j) Θ -
        ∫ u, (f * h₀_bc) u ∂weightedSurfaceAreaMeasure C (Kseq j) Θ)
      atTop (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set B : ℝ := (‖f‖ + 1) * M_S
    have hB_pos : 0 < B := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((Metric.tendstoUniformlyOn_iff.mp hunif) (ε / (2 * B)) (by positivity))
    refine eventually_atTop.mpr ⟨N, fun j hj ↦ ?_⟩
    have : IsFiniteMeasure (weightedSurfaceAreaMeasure C (Kseq j) Θ) :=
      isFiniteMeasure_weightedSurfaceAreaMeasure hsal hint (hKseq j).isCPseudoCone hΘ
    have hcont_hj : Continuous (fun u : omegaDualCone C ↦ absPseudoSupportFun (Kseq j) u.1.1) :=
      (continuousOn_absPseudoSupportFun (hKseq j).isCPseudoCone.nonempty
        (hKseq j).isCPseudoCone.subset).comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) fun u ↦ u.2
    have hbdd_hj : ∀ u : omegaDualCone C,
        ‖f u * absPseudoSupportFun (Kseq j) u.1.1‖ ≤ ‖f‖ * pseudoConeDist (Kseq j) := fun u ↦ by
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (absPseudoSupportFun_pos (hKseq j).isCPseudoCone u.2).le]
      exact mul_le_mul (f.norm_coe_le_norm u) (hsupp_le_dist (hKseq j).isCPseudoCone u)
        (absPseudoSupportFun_pos (hKseq j).isCPseudoCone u.2).le (norm_nonneg f)
    have hint1 : Integrable (fun u : omegaDualCone C ↦ f u * absPseudoSupportFun (Kseq j) u.1.1)
        (weightedSurfaceAreaMeasure C (Kseq j) Θ) :=
      (integrable_const (‖f‖ * pseudoConeDist (Kseq j))).mono'
        (f.continuous.mul hcont_hj).aestronglyMeasurable (Eventually.of_forall hbdd_hj)
    have hint2 : Integrable (fun u : omegaDualCone C ↦ (f * h₀_bc) u)
        (weightedSurfaceAreaMeasure C (Kseq j) Θ) := (f * h₀_bc).integrable _
    have hcomp_zero : weightedSurfaceAreaMeasure C (Kseq j) Θ {u : omegaDualCone C | u.1 ∉ ϖ} = 0 :=
      weightedSurfaceAreaMeasure_compl_eq_zero_of_isCDetermined hsal hint hϖ_cpt hϖ_sub (hKseq j) hΘ
    have hae_ϖ : ∀ᵐ u ∂weightedSurfaceAreaMeasure C (Kseq j) Θ, u.1 ∈ ϖ := by
      rw [ae_iff]
      exact hcomp_zero
    have hae_bound : ∀ᵐ u ∂weightedSurfaceAreaMeasure C (Kseq j) Θ,
        ‖f u * absPseudoSupportFun (Kseq j) u.1.1 - (f * h₀_bc) u‖ ≤
          (‖f‖ + 1) * (ε / (2 * B)) := by
      filter_upwards [hae_ϖ] with u huϖ
      have hsub : f u * absPseudoSupportFun (Kseq j) u.1.1 - (f * h₀_bc) u =
          f u * (absPseudoSupportFun (Kseq j) u.1.1 - absPseudoSupportFun K₀ u.1.1) := by
        change f u * absPseudoSupportFun (Kseq j) u.1.1 - f u * h₀_bc u = _
        dsimp [h₀_bc]
        ring
      rw [hsub, Real.norm_eq_abs, abs_mul]
      have hd := hN j hj u.1 huϖ
      rw [Real.dist_eq, abs_sub_comm] at hd
      have hf_le : |f u| ≤ ‖f‖ + 1 := by
        have h1 : |f u| ≤ ‖f‖ := Real.norm_eq_abs (f u) ▸ f.norm_coe_le_norm u
        linarith
      exact mul_le_mul hf_le hd.le (abs_nonneg _) (by positivity)
    rw [Real.dist_eq, sub_zero, ← integral_sub hint1 hint2, ← Real.norm_eq_abs]
    calc ‖∫ u, (f u * absPseudoSupportFun (Kseq j) u.1.1 - (f * h₀_bc) u)
            ∂weightedSurfaceAreaMeasure C (Kseq j) Θ‖
        ≤ ∫ u, ‖f u * absPseudoSupportFun (Kseq j) u.1.1 - (f * h₀_bc) u‖
            ∂weightedSurfaceAreaMeasure C (Kseq j) Θ := norm_integral_le_integral_norm _
      _ ≤ ∫ _, ((‖f‖ + 1) * (ε / (2 * B)))
            ∂weightedSurfaceAreaMeasure C (Kseq j) Θ :=
          integral_mono_ae (hint1.sub hint2).norm (integrable_const _) hae_bound
      _ = ((‖f‖ + 1) * (ε / (2 * B))) *
            (weightedSurfaceAreaMeasure C (Kseq j) Θ).real Set.univ := by
          rw [integral_const, Measure.real, smul_eq_mul, mul_comm]
      _ ≤ ((‖f‖ + 1) * (ε / (2 * B))) * M_S :=
          mul_le_mul_of_nonneg_left (hM_S j) (by positivity)
      _ = ε / 2 := by dsimp [B]; field_simp [hM_S_pos.ne']
      _ < ε := half_lt_self hε
  have hcomb : Tendsto
      (fun j ↦ ∫ u, f u * absPseudoSupportFun (Kseq j) u.1.1
        ∂weightedSurfaceAreaMeasure C (Kseq j) Θ)
      atTop
      (nhds (∫ u, (f * h₀_bc) u ∂weightedSurfaceAreaMeasure C K₀ Θ)) := by
    have h := hdiff_lim.add hS_lim
    simp only [sub_add_cancel, zero_add] at h
    exact h
  have hscaled : Tendsto
      (fun j ↦ ((Module.finrank ℝ E : ℝ) - q)⁻¹ *
        ∫ u, f u * absPseudoSupportFun (Kseq j) u.1.1 ∂weightedSurfaceAreaMeasure C (Kseq j) Θ)
      atTop
      (nhds (((Module.finrank ℝ E : ℝ) - q)⁻¹ *
        ∫ u, (f * h₀_bc) u ∂weightedSurfaceAreaMeasure C K₀ Θ)) :=
    hcomb.const_mul _
  have hlim0 : ∫ u, f u ∂(mkFiniteMeasure' (weightedConeVolumeMeasure C K₀ Θ)
      (isFiniteMeasure_weightedConeVolumeMeasure hsal hint hK₀.isCPseudoCone hΘ)) =
      ((Module.finrank ℝ E : ℝ) - q)⁻¹ *
        ∫ u, (f * h₀_bc) u ∂weightedSurfaceAreaMeasure C K₀ Θ := by
    change ∫ u, f u ∂(weightedConeVolumeMeasure C K₀ Θ) = _
    have : IsFiniteMeasure (weightedSurfaceAreaMeasure C K₀ Θ) :=
      isFiniteMeasure_weightedSurfaceAreaMeasure hsal hint hK₀.isCPseudoCone hΘ
    have : IsFiniteMeasure (weightedConeVolumeMeasure C K₀ Θ) :=
      isFiniteMeasure_weightedConeVolumeMeasure hsal hint hK₀.isCPseudoCone hΘ
    rw [weightedConeVolumeMeasure_eq_withDensity_weightedSurfaceAreaMeasure hsal hint
      hK₀.isCPseudoCone hΘ]
    set g₀ : omegaDualCone C → ℝ := fun u ↦
      ((Module.finrank ℝ E : ℝ) - q)⁻¹ * absPseudoSupportFun K₀ u.1.1
    have hcont_h₀ : Continuous g₀ :=
      continuous_const.mul
        ((continuousOn_absPseudoSupportFun hK₀.isCPseudoCone.nonempty
          hK₀.isCPseudoCone.subset).comp_continuous
          (continuous_subtype_val.comp continuous_subtype_val) fun u ↦ u.2)
    have hnonneg : ∀ u : omegaDualCone C, 0 ≤ g₀ u := fun u ↦
      mul_nonneg (inv_nonneg.mpr hnq_pos.le) (absPseudoSupportFun_pos hK₀.isCPseudoCone u.2).le
    have hnn_eq : (fun u : omegaDualCone C ↦ ENNReal.ofReal (g₀ u)) =
        (fun u : omegaDualCone C ↦ ((Real.toNNReal ∘ g₀) u : ℝ≥0∞)) :=
      funext fun u ↦ by
        rw [ENNReal.ofReal_eq_coe_nnreal (hnonneg u)]
        congr 1
        ext
        simp [hnonneg u]
    rw [hnn_eq,
      integral_withDensity_eq_integral_smul (continuous_real_toNNReal.comp hcont_h₀).measurable]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [NNReal.smul_def, Real.coe_toNNReal _ (hnonneg u), smul_eq_mul]
    dsimp [g₀, h₀_bc]
    rw [mul_apply]
    change _ = ((Module.finrank ℝ E : ℝ) - q)⁻¹ * (f u * absPseudoSupportFun K₀ u.1.1)
    ring
  rw [hlim0]
  refine hscaled.congr fun j ↦ ?_
  change _ = ∫ u, f u ∂(weightedConeVolumeMeasure C (Kseq j) Θ)
  have : IsFiniteMeasure (weightedSurfaceAreaMeasure C (Kseq j) Θ) :=
    isFiniteMeasure_weightedSurfaceAreaMeasure hsal hint (hKseq j).isCPseudoCone hΘ
  have : IsFiniteMeasure (weightedConeVolumeMeasure C (Kseq j) Θ) :=
    isFiniteMeasure_weightedConeVolumeMeasure hsal hint (hKseq j).isCPseudoCone hΘ
  rw [weightedConeVolumeMeasure_eq_withDensity_weightedSurfaceAreaMeasure hsal hint
    (hKseq j).isCPseudoCone hΘ]
  set gj : omegaDualCone C → ℝ := fun u ↦
    ((Module.finrank ℝ E : ℝ) - q)⁻¹ * absPseudoSupportFun (Kseq j) u.1.1
  have hcont_hj : Continuous gj :=
    continuous_const.mul
      ((continuousOn_absPseudoSupportFun (hKseq j).isCPseudoCone.nonempty
        (hKseq j).isCPseudoCone.subset).comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) fun u ↦ u.2)
  have hnonneg : ∀ u : omegaDualCone C, 0 ≤ gj u := fun u ↦
    mul_nonneg (inv_nonneg.mpr hnq_pos.le)
      (absPseudoSupportFun_pos (hKseq j).isCPseudoCone u.2).le
  have hnn_eq : (fun u : omegaDualCone C ↦ ENNReal.ofReal (gj u)) =
      (fun u : omegaDualCone C ↦ ((Real.toNNReal ∘ gj) u : ℝ≥0∞)) :=
    funext fun u ↦ by
      rw [ENNReal.ofReal_eq_coe_nnreal (hnonneg u)]
      congr 1
      ext
      simp [hnonneg u]
  rw [hnn_eq,
    integral_withDensity_eq_integral_smul (continuous_real_toNNReal.comp hcont_hj).measurable]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [NNReal.smul_def, Real.coe_toNNReal _ (hnonneg u), smul_eq_mul]
  dsimp [gj]
  ring

/-! ### Section 2: Lemma 7 (`\label{L3.7}`) — Truncation convergence & Portmanteau restriction -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Truncation convergence (`\label{3.7}` → $K_j^{(\varpi)} \to K_0^{(\varpi)}$)**:
if $K_j \cap C^-(t) \to K_0 \cap C^-(t)$ and
$\bm{x}_{K_0}(\varpi) \subset \{y \in E : \langle y, v \rangle < t\}$ for a nonempty compact
$\varpi \subset \Omega_{C^\circ}$, then `coneTrunc C ϖ (Kseq j)` converges to
`coneTrunc C ϖ K₀`. -/
theorem tendsto_coneTrunc_of_cap
    {C : ProperCone ℝ E} (hint : (interior (C : Set E)).Nonempty)
    {v : E} (hv : -v ∈ interior (polarCone C : Set E))
    {ϖ : Set (Metric.sphere (0 : E) 1)} (hϖ_ne : ϖ.Nonempty) (hϖ_cpt : IsCompact ϖ)
    (hϖ_sub : ϖ ⊆ omegaDualCone C)
    {Kseq : ℕ → Set E} {K₀ : Set E}
    (hKseq : ∀ j, IsCPseudoCone C (Kseq j)) (hK₀ : IsCPseudoCone C K₀)
    {t : ℝ}
    (hrev₀ : revSphericalImage K₀ ϖ ⊆ {y : E | ⟪y, v⟫ < t})
    (hcap_seq : ∀ j, (Kseq j ∩ coneCap C v t).Nonempty)
    (hcap₀ : (K₀ ∩ coneCap C v t).Nonempty)
    (hhd : Tendsto (fun j ↦ hausdorffDist (Kseq j ∩ coneCap C v t) (K₀ ∩ coneCap C v t))
      atTop (nhds 0)) :
    TendstoPseudoCone C v (fun j ↦ coneTrunc C ϖ (Kseq j)) (coneTrunc C ϖ K₀) := by
  obtain ⟨p, hp⟩ := hint
  obtain ⟨c₁, hc₁, hv_inner⟩ := exists_pos_mul_norm_le_inner_of_neg_mem_interior_polarCone hv
  have hp0 : p ≠ 0 := by
    rintro rfl
    obtain ⟨u₀, hu₀⟩ := hϖ_ne
    have hu₀0 : u₀.1 ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere u₀; simp [h0] at h1
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
    let z : E := (r / (2 * ‖u₀.1‖)) • u₀.1
    have hz_pos : 0 < ‖z‖ := by
      dsimp [z]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      positivity
    have hz_mem : z ∈ C := hball (by
      dsimp [z]
      rw [Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (by positivity), mem_sphere_zero_iff_norm.mp u₀.2]
      linarith)
    have hnegz_mem : -z ∈ C := hball (by
      dsimp [z]
      rw [Metric.mem_ball, dist_zero_right, norm_neg, norm_smul,
        Real.norm_of_nonneg (by positivity), mem_sphere_zero_iff_norm.mp u₀.2]
      linarith)
    have h1 := hv_inner z hz_mem
    have h2 := hv_inner (-z) hnegz_mem
    rw [norm_neg, inner_neg_left] at h2
    linarith [mul_pos hc₁ hz_pos]
  have hC_ne : ∃ q ∈ C, q ≠ 0 := ⟨p, interior_subset hp, hp0⟩
  have hloc₀ : ∀ x ∈ K₀, ∀ u ∈ ϖ, ⟪x, u.1⟫ = pseudoSupportFun K₀ u.1 → ⟪x, v⟫ < t := by
    intro x hxK₀ u huϖ hx_eq
    have hx_fr : x ∈ frontier K₀ := by
      refine ⟨subset_closure hxK₀, fun hx_int ↦ ?_⟩
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_int)
      have hzK₀ : x + (r / 2) • u.1 ∈ K₀ := hball (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (half_pos hr).le, norm_eq_of_mem_sphere u, mul_one]; linarith)
      have hle := inner_le_pseudoSupportFun hK₀.subset (interior_subset (hϖ_sub huϖ)) hzK₀
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere u, real_inner_comm, hx_eq] at hle
      linarith
    exact hrev₀ ⟨hx_fr, u, huϖ, hx_eq⟩
  have hunif := (tendstoUniformlyOn_absPseudoSupportFun_of_cap hv hϖ_cpt hϖ_sub
    hKseq hK₀ hcap_seq hcap₀ hhd hloc₀).2
  have hfun_eq : (fun j ↦ coneTrunc C ϖ (Kseq j)) =
      (fun j ↦ coneWulffShape C ϖ (fun u ↦ absPseudoSupportFun (Kseq j) u.1)) :=
    funext fun j ↦ coneTrunc_eq_coneWulffShape C ϖ (Kseq j)
  rw [hfun_eq, coneTrunc_eq_coneWulffShape C ϖ K₀]
  exact tendstoPseudoCone_coneWulffShape hC_ne hv hϖ_ne hϖ_cpt hϖ_sub
    (fun j ↦ (continuousOn_absPseudoSupportFun (hKseq j).nonempty (hKseq j).subset).comp
      continuous_subtype_val.continuousOn fun _ hu ↦ hϖ_sub hu)
    (fun j u hu ↦ absPseudoSupportFun_pos (hKseq j) (hϖ_sub hu))
    ((continuousOn_absPseudoSupportFun hK₀.nonempty hK₀.subset).comp
      continuous_subtype_val.continuousOn fun _ hu ↦ hϖ_sub hu)
    (fun u hu ↦ absPseudoSupportFun_pos hK₀ (hϖ_sub hu))
    hunif

omit [MeasurableSpace E] [BorelSpace E] in
/-- For a $C$-pseudo-cone `K` and subsets `A ⊆ interior ϖ` with `ϖ ⊆ omegaDualCone C`, the
preimages `nuPreimage C (coneTrunc C ϖ K) A` and `nuPreimage C K A` coincide (`\label{3.8}`). -/
theorem nuPreimage_coneTrunc_eq_of_subset_interior
    {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K)
    {A ϖ : Set (Metric.sphere (0 : E) 1)}
    (hϖ_sub : ϖ ⊆ omegaDualCone C) (hA_int : A ⊆ interior ϖ) :
    nuPreimage C (coneTrunc C ϖ K) A = nuPreimage C K A := by
  rcases A.eq_empty_or_nonempty with rfl | hA_ne
  · simp
  have hϖ_ne : ϖ.Nonempty := hA_ne.mono (hA_int.trans interior_subset)
  have hϖ_pol : ∀ u ∈ ϖ, u.1 ∈ polarCone C := fun u hu ↦ interior_subset (hϖ_sub hu)
  have hL : IsCPseudoCone C (coneTrunc C ϖ K) := isCPseudoCone_coneTrunc hϖ_ne hϖ_sub hK
  have hK_sub_L : K ⊆ coneTrunc C ϖ K := subset_coneTrunc hK.subset hϖ_pol
  have hrev_eq : revSphericalImage (coneTrunc C ϖ K) A = revSphericalImage K A :=
    (revSphericalImage_coneTrunc_eq hK hϖ_sub hA_int).symm
  have hrev_single : ∀ {u : Metric.sphere (0 : E) 1}, u ∈ interior ϖ →
      revSphericalImage (coneTrunc C ϖ K) {u} = revSphericalImage K {u} := fun hu ↦
    (revSphericalImage_coneTrunc_eq hK hϖ_sub (Set.singleton_subset_iff.mpr hu)).symm
  ext y
  simp only [mem_nuPreimage, mem_smoothInnerBoundary]
  constructor
  · rintro ⟨⟨⟨hy_inL, hy_nsL⟩, _⟩, u, huA, hnorL⟩
    have hy_frL : y ∈ frontier (coneTrunc C ϖ K) := hy_inL.1
    have hy_intC : y ∈ interior (C : Set E) := hy_inL.2
    have hy_revL : y ∈ revSphericalImage (coneTrunc C ϖ K) A :=
      ⟨hy_frL, u, huA, hnorL.eq_pseudoSupportFun hL⟩
    have hy_revK : y ∈ revSphericalImage K A := hrev_eq ▸ hy_revL
    obtain ⟨hy_frK, u', hu'A, hy_eqK'⟩ := hy_revK
    have hu'_int : u' ∈ interior ϖ := hA_int hu'A
    have hu'_dual : u' ∈ omegaDualCone C := hϖ_sub (interior_subset hu'_int)
    have hnorK' : IsPseudoOuterNormal K y u'.1 := by
      refine ⟨hy_frK, norm_eq_of_mem_sphere u', fun z hzK ↦ ?_⟩
      have hle := inner_le_pseudoSupportFun hK.subset (interior_subset hu'_dual) hzK
      rw [real_inner_comm] at hle
      rw [inner_sub_left, hy_eqK']
      linarith
    have hsupp_eq' : pseudoSupportFun (coneTrunc C ϖ K) u'.1 = pseudoSupportFun K u'.1 := by
      have habs := absPseudoSupportFun_coneTrunc_eq hK.nonempty hK.subset
        hϖ_pol (interior_subset hu'_int)
      rw [absPseudoSupportFun_def, absPseudoSupportFun_def] at habs
      linarith
    have hnorL' : IsPseudoOuterNormal (coneTrunc C ϖ K) y u'.1 := by
      refine ⟨hy_frL, norm_eq_of_mem_sphere u', fun z hzL ↦ ?_⟩
      have hle := inner_le_pseudoSupportFun hL.subset
        (interior_subset (hϖ_sub (interior_subset hu'_int))) hzL
      rw [real_inner_comm] at hle
      rw [inner_sub_left, hy_eqK', ← hsupp_eq']
      linarith
    have hy_nsK : y ∉ singularBoundary K := by
      intro hy_singK
      apply hy_nsL
      refine ⟨hy_frL, ?_⟩
      rintro ⟨w₀, _, huniqL⟩
      have hex_other : ∃ w : Metric.sphere (0 : E) 1, IsPseudoOuterNormal K y w.1 ∧ w ≠ u' := by
        by_contra hno
        push Not at hno
        exact hy_singK.2 ⟨u', hnorK', fun w hw ↦ hno w hw⟩
      obtain ⟨w, hnorK_w, hw_ne⟩ := hex_other
      let ray : ℝ → E := fun s ↦ (1 - s) • u'.1 + s • w.1
      have hray_cont : Continuous ray :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hray0 : ray 0 = u'.1 := by simp [ray]
      have hray_norm0 : ‖ray 0‖ = 1 := by simp [hray0, norm_eq_of_mem_sphere u']
      have hev_ne : ∀ᶠ s in 𝓝 (0 : ℝ), ray s ≠ 0 := by
        filter_upwards [hray_cont.norm.continuousAt.eventually
          (Ioi_mem_nhds (by change (0 : ℝ) < ‖ray 0‖; linarith [hray_norm0]))] with s hs h0
        simp [h0] at hs
      obtain ⟨U, hU_open, hU_eq⟩ :=
        Topology.IsInducing.subtypeVal.isOpen_iff.mp (isOpen_interior (s := ϖ))
      have hu'_U : ray 0 ∈ U := by
        rw [hray0]
        have : u' ∈ interior ϖ := hA_int hu'A
        rw [← hU_eq] at this
        exact this
      have hev_U : ∀ᶠ s in 𝓝 (0 : ℝ), ‖ray s‖⁻¹ • ray s ∈ U := by
        have hcont_unit : ContinuousAt (fun s : ℝ ↦ ‖ray s‖⁻¹ • ray s) 0 :=
          ((hray_cont.norm.continuousAt.inv₀ (by linarith [hray_norm0])).smul
            hray_cont.continuousAt)
        refine hcont_unit.eventually (hU_open.mem_nhds ?_)
        simpa [hray_norm0] using hu'_U
      obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.mem_nhds_iff.mp (hev_ne.and hev_U)
      set s : ℝ := min (r₀ / 2) (1 / 2)
      have hs_pos : 0 < s := lt_min (half_pos hr₀_pos) (by norm_num)
      have hs_lt1 : s < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have hs_mem : s ∈ Metric.ball (0 : ℝ) r₀ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀_pos)
      obtain ⟨hs_ne, hs_U⟩ := hr₀_ball hs_mem
      let wt : Metric.sphere (0 : E) 1 := ⟨‖ray s‖⁻¹ • ray s, by
        rw [mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hs_ne)]⟩
      have hwt_int : wt ∈ interior ϖ := by
        rw [← hU_eq]; exact hs_U
      have hnorK_wt : IsPseudoOuterNormal K y wt.1 := by
        refine ⟨hy_frK, norm_eq_of_mem_sphere wt, fun z hzK ↦ ?_⟩
        change ⟪z - y, ‖ray s‖⁻¹ • ray s⟫ ≤ 0
        rw [real_inner_smul_right]
        refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) ?_
        dsimp [ray]
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) (hnorK'.2.2 z hzK))
          (mul_nonpos_of_nonneg_of_nonpos hs_pos.le (hnorK_w.2.2 z hzK))
      have hy_revK_wt : y ∈ revSphericalImage K {wt} :=
        ⟨hy_frK, wt, Set.mem_singleton wt, hnorK_wt.eq_pseudoSupportFun hK⟩
      have hy_revL_wt : y ∈ revSphericalImage (coneTrunc C ϖ K) {wt} :=
        (hrev_single hwt_int).symm ▸ hy_revK_wt
      obtain ⟨_, wt', hwt'_eq, hy_eqL_wt⟩ := hy_revL_wt
      rw [Set.mem_singleton_iff] at hwt'_eq
      rw [hwt'_eq] at hy_eqL_wt
      have hnorL_wt : IsPseudoOuterNormal (coneTrunc C ϖ K) y wt.1 := by
        refine ⟨hy_frL, norm_eq_of_mem_sphere wt, fun z hzL ↦ ?_⟩
        have hle := inner_le_pseudoSupportFun hL.subset
          (interior_subset (hϖ_sub (interior_subset hwt_int))) hzL
        rw [real_inner_comm] at hle
        rw [inner_sub_left, hy_eqL_wt]
        linarith
      have hwt_eq_u' : wt = u' := (huniqL wt hnorL_wt).trans (huniqL u' hnorL').symm
      have hray_col : ray s = ‖ray s‖ • u'.1 := by
        have h1 : wt.1 = u'.1 := congrArg Subtype.val hwt_eq_u'
        change ‖ray s‖⁻¹ • ray s = u'.1 at h1
        calc ray s = ‖ray s‖ • (‖ray s‖⁻¹ • ray s) :=
              (smul_inv_smul₀ (norm_ne_zero_iff.mpr hs_ne) _).symm
          _ = ‖ray s‖ • u'.1 := by rw [h1]
      have hw_eq : s • w.1 = (‖ray s‖ - (1 - s)) • u'.1 := by
        dsimp [ray] at hray_col
        rw [sub_smul]
        have h2 : s • w.1 = ((1 - s) • u'.1 + s • w.1) - (1 - s) • u'.1 := by abel
        rw [h2, hray_col]
      have hw_val : w.1 = ((‖ray s‖ - (1 - s)) / s) • u'.1 := by
        calc w.1 = s⁻¹ • (s • w.1) := (inv_smul_smul₀ hs_pos.ne' _).symm
          _ = s⁻¹ • ((‖ray s‖ - (1 - s)) • u'.1) := by rw [hw_eq]
          _ = ((‖ray s‖ - (1 - s)) / s) • u'.1 := by rw [smul_smul, div_eq_inv_mul]
      set c : ℝ := (‖ray s‖ - (1 - s)) / s
      have hc_abs : |c| = 1 := by
        have h1 := norm_eq_of_mem_sphere w
        rw [hw_val, norm_smul, norm_eq_of_mem_sphere u', mul_one] at h1
        exact h1
      rcases abs_eq zero_le_one |>.mp hc_abs with hc1 | hcm1
      · apply hw_ne
        apply Subtype.ext
        rw [hw_val, hc1, one_smul]
      · have hcu : w.1 = -u'.1 := by rw [hw_val, hcm1, neg_one_smul]
        have hy_inner_neg : ⟪y, u'.1⟫ < 0 := by
          obtain ⟨c₀, hc₀, hbound⟩ :=
            exists_pos_mul_norm_le_neg_inner_of_isCompact_subset_omegaDualCone
              isCompact_singleton (Set.singleton_subset_iff.mpr hu'_dual)
          have hy0 : y ≠ 0 := fun h0 ↦ hK.zero_notMem (h0 ▸ hK.isClosed.frontier_subset hy_frK)
          have h1 := hbound y (interior_subset hy_intC) u' (Set.mem_singleton u')
          linarith [mul_pos hc₀ (norm_pos_iff.mpr hy0)]
        have hy_mem_K : y ∈ K := hK.isClosed.frontier_subset hy_frK
        have hy2_mem_K : y + y ∈ K :=
          hK.add_mem_of_mem_cone hy_mem_K (interior_subset hy_intC)
        have h1 : ⟪(y + y) - y, u'.1⟫ ≤ 0 := hnorK'.2.2 (y + y) hy2_mem_K
        have h2 : ⟪(y + y) - y, -u'.1⟫ ≤ 0 := by
          rw [← hcu]
          exact hnorK_w.2.2 (y + y) hy2_mem_K
        rw [add_sub_cancel_left] at h1 h2
        rw [inner_neg_right] at h2
        linarith
    exact ⟨⟨⟨⟨hy_frK, hy_intC⟩, hy_nsK⟩, u', hu'_dual, hnorK'⟩, u', hu'A, hnorK'⟩
  · rintro ⟨⟨⟨hy_inK, hy_nsK⟩, _⟩, u, huA, hnorK⟩
    have hy_frK : y ∈ frontier K := hy_inK.1
    have hy_intC : y ∈ interior (C : Set E) := hy_inK.2
    have hu_int : u ∈ interior ϖ := hA_int huA
    have hu_dual : u ∈ omegaDualCone C := hϖ_sub (interior_subset hu_int)
    have hy_revK : y ∈ revSphericalImage K A :=
      ⟨hy_frK, u, huA, hnorK.eq_pseudoSupportFun hK⟩
    have hy_revL : y ∈ revSphericalImage (coneTrunc C ϖ K) A := hrev_eq.symm ▸ hy_revK
    obtain ⟨hy_frL, _, _, _⟩ := hy_revL
    have hsupp_eq : pseudoSupportFun (coneTrunc C ϖ K) u.1 = pseudoSupportFun K u.1 := by
      have habs := absPseudoSupportFun_coneTrunc_eq hK.nonempty hK.subset
        hϖ_pol (interior_subset hu_int)
      rw [absPseudoSupportFun_def, absPseudoSupportFun_def] at habs
      linarith
    have hnorL : IsPseudoOuterNormal (coneTrunc C ϖ K) y u.1 := by
      refine ⟨hy_frL, norm_eq_of_mem_sphere u, fun z hzL ↦ ?_⟩
      have hle := inner_le_pseudoSupportFun hL.subset
        (interior_subset (hϖ_sub (interior_subset hu_int))) hzL
      rw [real_inner_comm] at hle
      rw [inner_sub_left, hnorK.eq_pseudoSupportFun hK, ← hsupp_eq]
      linarith
    have huniqK : ∀ w : Metric.sphere (0 : E) 1, IsPseudoOuterNormal K y w.1 → w = u := by
      intro w hwK
      by_contra hne
      apply hy_nsK
      refine ⟨hy_frK, ?_⟩
      rintro ⟨w₀, _, huniq⟩
      exact hne ((huniq w hwK).trans (huniq u hnorK).symm)
    have hy_nsL : y ∉ singularBoundary (coneTrunc C ϖ K) := by
      intro hy_singL
      exact hy_singL.2 ⟨u, hnorL, fun w hwL ↦
        huniqK w ⟨hy_frK, hwL.2.1, fun z hzK ↦ hwL.2.2 z (hK_sub_L hzK)⟩⟩
    exact ⟨⟨⟨⟨hy_frL, hy_intC⟩, hy_nsL⟩, u, hu_dual, hnorL⟩, u, huA, hnorL⟩

private lemma tendsto_restrict_of_frontier_eq_zero
    {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    {νseq : ℕ → FiniteMeasure Ω} {ν₀ : FiniteMeasure Ω}
    (hlim : Tendsto νseq atTop (nhds ν₀))
    {ω : Set Ω} (hω_meas : MeasurableSet ω)
    (hbdry : (ν₀ : Measure Ω) (frontier ω) = 0) :
    Tendsto (fun j ↦ (νseq j).restrict ω) atTop (nhds (ν₀.restrict ω)) := by
  have h_nonneg_bdd : ∀ (g : Ω →ᵇ ℝ), (∀ x, 0 ≤ g x) →
      Tendsto (fun j ↦ ∫ x, g x ∂((νseq j).restrict ω)) atTop
        (nhds (∫ x, g x ∂(ν₀.restrict ω))) := by
    intro g hg_nonneg
    set M : ℝ := ‖g‖ + 1
    have hM_pos : 0 < M := by positivity
    have hg_le_M : ∀ x, g x ≤ M := fun x ↦ by
      have h1 : g x ≤ ‖g x‖ := Real.le_norm_self _
      linarith [g.norm_coe_le_norm x]
    let hi_fn : ℕ → Ω →ᵇ ℝ := fun k ↦
      { toFun := fun x ↦ g x * (thickenedIndicator (by positivity : (0 : ℝ) < 1 / (k + 1))
          (closure ω) x : ℝ)
        continuous_toFun := g.continuous.mul (NNReal.continuous_coe.comp
          (thickenedIndicator (by positivity : (0 : ℝ) < 1 / (k + 1)) (closure ω)).continuous)
        map_bounded' := ⟨2 * M, fun x y ↦ by
          rw [Real.dist_eq, abs_le]
          have h1 : 0 ≤ g x * (thickenedIndicator (by positivity : (0 : ℝ) < 1 / (k + 1))
              (closure ω) x : ℝ) :=
            mul_nonneg (hg_nonneg x) (NNReal.coe_nonneg _)
          have h2 : g x * (thickenedIndicator (by positivity : (0 : ℝ) < 1 / (k + 1))
              (closure ω) x : ℝ) ≤ M := by
            calc g x * (thickenedIndicator (by positivity : (0 : ℝ) < 1 / (k + 1))
                (closure ω) x : ℝ) ≤ M * 1 :=
                  mul_le_mul (hg_le_M x)
                    (by exact_mod_cast thickenedIndicator_le_one _ _ x)
                    (NNReal.coe_nonneg _) hM_pos.le
              _ = M := mul_one M
          have h3 : 0 ≤ g y * (thickenedIndicator (by positivity : (0 : ℝ) < 1 / (k + 1))
              (closure ω) y : ℝ) :=
            mul_nonneg (hg_nonneg y) (NNReal.coe_nonneg _)
          have h4 : g y * (thickenedIndicator (by positivity : (0 : ℝ) < 1 / (k + 1))
              (closure ω) y : ℝ) ≤ M := by
            calc g y * (thickenedIndicator (by positivity : (0 : ℝ) < 1 / (k + 1))
                (closure ω) y : ℝ) ≤ M * 1 :=
                  mul_le_mul (hg_le_M y)
                    (by exact_mod_cast thickenedIndicator_le_one _ _ y)
                    (NNReal.coe_nonneg _) hM_pos.le
              _ = M := mul_one M
          constructor <;> linarith⟩ }
    let lo_fn : ℕ → Ω →ᵇ ℝ := fun k ↦
      { toFun := fun x ↦ g x * (1 - (thickenedIndicator (by positivity : (0 : ℝ) < 1 / (k + 1))
          (interior ω)ᶜ x : ℝ))
        continuous_toFun := g.continuous.mul (continuous_const.sub (NNReal.continuous_coe.comp
          (thickenedIndicator (by positivity : (0 : ℝ) < 1 / (k + 1)) (interior ω)ᶜ).continuous))
        map_bounded' := ⟨2 * M, fun x y ↦ by
          rw [Real.dist_eq, abs_le]
          have hb_x : (thickenedIndicator (by positivity : (0 : ℝ) < 1 / (k + 1))
              (interior ω)ᶜ x : ℝ) ≤ 1 := by
            exact_mod_cast thickenedIndicator_le_one _ _ x
          have hb_y : (thickenedIndicator (by positivity : (0 : ℝ) < 1 / (k + 1))
              (interior ω)ᶜ y : ℝ) ≤ 1 := by
            exact_mod_cast thickenedIndicator_le_one _ _ y
          have h1 : 0 ≤ g x * (1 - (thickenedIndicator (by positivity : (0 : ℝ) < 1 / (k + 1))
              (interior ω)ᶜ x : ℝ)) :=
            mul_nonneg (hg_nonneg x) (by linarith)
          have h2 : g x * (1 - (thickenedIndicator (by positivity : (0 : ℝ) < 1 / (k + 1))
              (interior ω)ᶜ x : ℝ)) ≤ M := by
            have h1m : 1 - (thickenedIndicator (by positivity : (0 : ℝ) < 1 / (k + 1))
                (interior ω)ᶜ x : ℝ) ≤ 1 := sub_le_self 1 (NNReal.coe_nonneg _)
            calc g x * (1 - (thickenedIndicator (by positivity : (0 : ℝ) < 1 / (k + 1))
                (interior ω)ᶜ x : ℝ)) ≤ M * 1 :=
                  mul_le_mul (hg_le_M x) h1m (by linarith) hM_pos.le
              _ = M := mul_one M
          have h3 : 0 ≤ g y * (1 - (thickenedIndicator (by positivity : (0 : ℝ) < 1 / (k + 1))
              (interior ω)ᶜ y : ℝ)) :=
            mul_nonneg (hg_nonneg y) (by linarith)
          have h4 : g y * (1 - (thickenedIndicator (by positivity : (0 : ℝ) < 1 / (k + 1))
              (interior ω)ᶜ y : ℝ)) ≤ M := by
            have h1m : 1 - (thickenedIndicator (by positivity : (0 : ℝ) < 1 / (k + 1))
                (interior ω)ᶜ y : ℝ) ≤ 1 := sub_le_self 1 (NNReal.coe_nonneg _)
            calc g y * (1 - (thickenedIndicator (by positivity : (0 : ℝ) < 1 / (k + 1))
                (interior ω)ᶜ y : ℝ)) ≤ M * 1 :=
                  mul_le_mul (hg_le_M y) h1m (by linarith) hM_pos.le
              _ = M := mul_one M
          constructor <;> linarith⟩ }
    have hlo_le_ind : ∀ k x, lo_fn k x ≤ ω.indicator g x := fun k x ↦ by
      by_cases hx : x ∈ interior ω
      · rw [Set.indicator_of_mem (interior_subset hx)]
        dsimp [lo_fn]
        have hnn : (0 : ℝ) ≤ (thickenedIndicator (by positivity : (0 : ℝ) < 1 / (k + 1))
            (interior ω)ᶜ x : ℝ) := NNReal.coe_nonneg _
        nlinarith [hg_nonneg x]
      · have hx_c : x ∈ (interior ω)ᶜ := hx
        have h1 : thickenedIndicator (by positivity : (0 : ℝ) < 1 / (k + 1))
            (interior ω)ᶜ x = 1 := thickenedIndicator_one _ _ hx_c
        dsimp [lo_fn]
        rw [h1, NNReal.coe_one, sub_self, mul_zero]
        exact Set.indicator_nonneg (fun y _ ↦ hg_nonneg y) x
    have hind_le_hi : ∀ k x, ω.indicator g x ≤ hi_fn k x := fun k x ↦ by
      by_cases hx : x ∈ ω
      · rw [Set.indicator_of_mem hx]
        have h1 : thickenedIndicator (by positivity : (0 : ℝ) < 1 / (k + 1))
            (closure ω) x = 1 := thickenedIndicator_one _ _ (subset_closure hx)
        dsimp [hi_fn]
        rw [h1, NNReal.coe_one, mul_one]
      · rw [Set.indicator_of_notMem hx]
        exact mul_nonneg (hg_nonneg x) (NNReal.coe_nonneg _)
    have hhi_tendsto : Tendsto (fun k ↦ ∫ x, hi_fn k x ∂(ν₀ : Measure Ω)) atTop
        (nhds (∫ x, g x ∂(ν₀.restrict ω))) := by
      have h_eq_cl : ∫ x, g x ∂(ν₀.restrict ω) =
          ∫ x, g x * ((closure ω).indicator (fun _ ↦ (1 : ℝ)) x) ∂(ν₀ : Measure Ω) := by
        have h_ae : (ω : Set Ω) =ᵐ[(ν₀ : Measure Ω)] closure ω := by
          rw [ae_eq_set]
          refine ⟨measure_mono_null (by rw [Set.sdiff_eq_empty.mpr subset_closure]) (by simp),
            measure_mono_null (fun x hx ↦ ?_) hbdry⟩
          exact ⟨hx.1, fun hx_int ↦ hx.2 (interior_subset hx_int)⟩
        rw [FiniteMeasure.restrict_measure_eq, ← integral_indicator hω_meas,
          integral_congr_ae (indicator_ae_eq_of_ae_eq_set h_ae)]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        by_cases hy : y ∈ closure ω
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, mul_one]
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]
      rw [h_eq_cl]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
        (fun k ↦ (hi_fn k).continuous.aestronglyMeasurable) (integrable_const M)
        (fun k ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
      · dsimp [hi_fn]
        rw [abs_of_nonneg (mul_nonneg (hg_nonneg x) (NNReal.coe_nonneg _))]
        calc g x * (thickenedIndicator (by positivity : (0 : ℝ) < 1 / (k + 1))
                (closure ω) x : ℝ) ≤ M * 1 :=
              mul_le_mul (hg_le_M x) (by exact_mod_cast thickenedIndicator_le_one _ _ x)
                (NNReal.coe_nonneg _) hM_pos.le
          _ = M := mul_one M
      · dsimp [hi_fn]
        have hpt := (tendsto_pi_nhds.mp (thickenedIndicator_tendsto_indicator_closure
            (fun n : ℕ ↦ by positivity : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1))
            tendsto_one_div_add_atTop_nhds_zero_nat (closure ω))) x
        rw [isClosed_closure.closure_eq] at hpt
        have hpt_r : Tendsto (fun k : ℕ ↦ (thickenedIndicator
            (by positivity : (0 : ℝ) < 1 / (k + 1)) (closure ω) x : ℝ)) atTop
            (nhds ((closure ω).indicator (fun _ ↦ (1 : ℝ)) x)) := by
          have h1 := NNReal.continuous_coe.continuousAt.tendsto.comp hpt
          by_cases hx : x ∈ closure ω
          · simp only [hx, Set.indicator_of_mem, NNReal.coe_one] at h1 ⊢
            exact h1
          · simp only [hx, not_false_eq_true, Set.indicator_of_notMem, NNReal.coe_zero] at h1 ⊢
            exact h1
        exact tendsto_const_nhds.mul hpt_r
    have hlo_tendsto : Tendsto (fun k ↦ ∫ x, lo_fn k x ∂(ν₀ : Measure Ω)) atTop
        (nhds (∫ x, g x ∂(ν₀.restrict ω))) := by
      have h_eq_int : ∫ x, g x ∂(ν₀.restrict ω) =
          ∫ x, g x * (1 - ((interior ω)ᶜ).indicator (fun _ ↦ (1 : ℝ)) x) ∂(ν₀ : Measure Ω) := by
        have h_ae : (ω : Set Ω) =ᵐ[(ν₀ : Measure Ω)] interior ω := by
          rw [ae_eq_set]
          refine ⟨measure_mono_null (fun x hx ↦
              show x ∈ frontier ω from ⟨subset_closure hx.1, hx.2⟩) hbdry,
            measure_mono_null (by rw [Set.sdiff_eq_empty.mpr interior_subset]) (by simp)⟩
        rw [FiniteMeasure.restrict_measure_eq, ← integral_indicator hω_meas,
          integral_congr_ae (indicator_ae_eq_of_ae_eq_set h_ae)]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        by_cases hy : y ∈ interior ω
        · have hyc : y ∉ (interior ω)ᶜ := not_not.mpr hy
          rw [Set.indicator_of_mem hy, Set.indicator_of_notMem hyc, sub_zero, mul_one]
        · have hyc : y ∈ (interior ω)ᶜ := hy
          rw [Set.indicator_of_notMem hy, Set.indicator_of_mem hyc, sub_self, mul_zero]
      rw [h_eq_int]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
        (fun k ↦ (lo_fn k).continuous.aestronglyMeasurable) (integrable_const M)
        (fun k ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
      · dsimp [lo_fn]
        have hb_x : (thickenedIndicator (by positivity : (0 : ℝ) < 1 / (k + 1))
            (interior ω)ᶜ x : ℝ) ≤ 1 := by
          exact_mod_cast thickenedIndicator_le_one _ _ x
        have h1m : 1 - (thickenedIndicator (by positivity : (0 : ℝ) < 1 / (k + 1))
            (interior ω)ᶜ x : ℝ) ≤ 1 := sub_le_self 1 (NNReal.coe_nonneg _)
        rw [abs_of_nonneg (mul_nonneg (hg_nonneg x) (by linarith))]
        calc g x * (1 - (thickenedIndicator (by positivity : (0 : ℝ) < 1 / (k + 1))
                (interior ω)ᶜ x : ℝ)) ≤ M * 1 :=
              mul_le_mul (hg_le_M x) h1m (by linarith) hM_pos.le
          _ = M := mul_one M
      · dsimp [lo_fn]
        have hpt := (tendsto_pi_nhds.mp (thickenedIndicator_tendsto_indicator_closure
            (fun n : ℕ ↦ by positivity : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1))
            tendsto_one_div_add_atTop_nhds_zero_nat (interior ω)ᶜ)) x
        rw [isOpen_interior.isClosed_compl.closure_eq] at hpt
        have hpt_r : Tendsto (fun k : ℕ ↦ (thickenedIndicator
            (by positivity : (0 : ℝ) < 1 / (k + 1)) (interior ω)ᶜ x : ℝ)) atTop
            (nhds (((interior ω)ᶜ).indicator (fun _ ↦ (1 : ℝ)) x)) := by
          have h1 := NNReal.continuous_coe.continuousAt.tendsto.comp hpt
          by_cases hx : x ∈ (interior ω)ᶜ
          · simp only [hx, Set.indicator_of_mem, NNReal.coe_one] at h1 ⊢
            exact h1
          · simp only [hx, not_false_eq_true, Set.indicator_of_notMem, NNReal.coe_zero] at h1 ⊢
            exact h1
        exact tendsto_const_nhds.mul (tendsto_const_nhds.sub hpt_r)
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨k₁, hk₁⟩ :=
      eventually_atTop.mp ((Metric.tendsto_nhds.mp hlo_tendsto) (ε / 2) (half_pos hε))
    obtain ⟨k₂, hk₂⟩ :=
      eventually_atTop.mp ((Metric.tendsto_nhds.mp hhi_tendsto) (ε / 2) (half_pos hε))
    set K : ℕ := max k₁ k₂
    have hK_lo : |∫ x, lo_fn K x ∂(ν₀ : Measure Ω) - ∫ x, g x ∂(ν₀.restrict ω)| < ε / 2 := by
      simpa [Real.dist_eq] using hk₁ K (le_max_left _ _)
    have hK_hi : |∫ x, hi_fn K x ∂(ν₀ : Measure Ω) - ∫ x, g x ∂(ν₀.restrict ω)| < ε / 2 := by
      simpa [Real.dist_eq] using hk₂ K (le_max_right _ _)
    have hweak_lo := (Metric.tendsto_nhds.mp
      ((FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) (lo_fn K))) (ε / 2) (half_pos hε)
    have hweak_hi := (Metric.tendsto_nhds.mp
      ((FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) (hi_fn K))) (ε / 2) (half_pos hε)
    filter_upwards [hweak_lo, hweak_hi] with j hj_lo hj_hi
    rw [Real.dist_eq] at hj_lo hj_hi ⊢
    have hmono_lo : ∫ x, lo_fn K x ∂(νseq j : Measure Ω) ≤ ∫ x, g x ∂((νseq j).restrict ω) := by
      rw [FiniteMeasure.restrict_measure_eq, ← integral_indicator hω_meas]
      exact integral_mono ((lo_fn K).integrable _)
        ((integrable_indicator_iff hω_meas).mpr (g.integrable _).integrableOn) (hlo_le_ind K)
    have hmono_hi : ∫ x, g x ∂((νseq j).restrict ω) ≤ ∫ x, hi_fn K x ∂(νseq j : Measure Ω) := by
      rw [FiniteMeasure.restrict_measure_eq, ← integral_indicator hω_meas]
      exact integral_mono ((integrable_indicator_iff hω_meas).mpr (g.integrable _).integrableOn)
        ((hi_fn K).integrable _) (hind_le_hi K)
    rw [abs_lt] at hK_lo hK_hi hj_lo hj_hi ⊢
    constructor <;> linarith
  have hmass_lim : Tendsto (fun j ↦ ((νseq j).restrict ω : Measure Ω).real Set.univ) atTop
      (nhds ((ν₀.restrict ω : Measure Ω).real Set.univ)) := by
    simpa using h_nonneg_bdd (BoundedContinuousFunction.const Ω 1) (fun _ ↦ zero_le_one)
  rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  set C₀ : ℝ := ‖f‖ + 1
  have hC₀ : 0 < C₀ := by positivity
  let g : Ω →ᵇ ℝ := f + BoundedContinuousFunction.const Ω C₀
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by
    change 0 ≤ f x + C₀
    have h1 : |f x| ≤ ‖f‖ := Real.norm_eq_abs (f x) ▸ f.norm_coe_le_norm x
    have h2 := neg_abs_le (f x)
    linarith
  have h1 := h_nonneg_bdd g hg_nn
  have h2 := hmass_lim.const_mul C₀
  have hsub := h1.sub h2
  have hlim0 : ∫ x, f x ∂(ν₀.restrict ω) =
      ∫ x, g x ∂(ν₀.restrict ω) - C₀ * (ν₀.restrict ω : Measure Ω).real Set.univ := by
    have hsum : ∫ x, g x ∂(ν₀.restrict ω) =
        ∫ x, f x ∂(ν₀.restrict ω) + C₀ * (ν₀.restrict ω : Measure Ω).real Set.univ := by
      have : (g : Ω → ℝ) = fun x ↦ f x + C₀ := by ext x; rfl
      rw [this, integral_add (f.integrable _) (integrable_const _)]
      simp [Measure.real, smul_eq_mul, mul_comm]
    linarith
  rw [hlim0]
  refine hsub.congr fun j ↦ ?_
  have hsum : ∫ x, g x ∂((νseq j).restrict ω) =
      ∫ x, f x ∂((νseq j).restrict ω) + C₀ * ((νseq j).restrict ω : Measure Ω).real Set.univ := by
    have : (g : Ω → ℝ) = fun x ↦ f x + C₀ := by ext x; rfl
    rw [this, integral_add (f.integrable _) (integrable_const _)]
    simp [Measure.real, smul_eq_mul, mul_comm]
  linarith

omit [MeasurableSpace E] [BorelSpace E] in
private lemma exists_cthickening_revSphericalImage_subset_openHalfspace
    {C : ProperCone ℝ E} {K₀ : Set E} (hK₀ : IsCPseudoCone C K₀)
    {S : Set (Metric.sphere (0 : E) 1)} (hS_ne : S.Nonempty) (hS_cpt : IsCompact S)
    (hS_sub : S ⊆ omegaDualCone C) {v : E} {t : ℝ}
    (hrev₀ : revSphericalImage K₀ S ⊆ {y : E | ⟪y, v⟫ < t}) :
    ∃ r > 0, revSphericalImage K₀ (Metric.cthickening r S) ⊆ {y : E | ⟪y, v⟫ < t} := by
  by_contra hno
  push Not at hno
  have hex_k : ∀ k : ℕ, ∃ x ∈ revSphericalImage K₀ (Metric.cthickening (1 / ((k : ℝ) + 1)) S),
      x ∉ {y : E | ⟪y, v⟫ < t} := fun k ↦
    Set.not_subset.mp (hno (1 / ((k : ℝ) + 1)) (by positivity))
  choose xseq hxseq_rev hxseq_not using hex_k
  have hex_u : ∀ k : ℕ, ∃ u ∈ Metric.cthickening (1 / ((k : ℝ) + 1)) S,
      ⟪xseq k, u.1⟫ = pseudoSupportFun K₀ u.1 := fun k ↦
    let ⟨_, u, hu, heq⟩ := hxseq_rev k; ⟨u, hu, heq⟩
  choose useq huseq_cthick huseq_eq using hex_u
  have huseq_in1 : ∀ k : ℕ, useq k ∈ Metric.cthickening 1 S := fun k ↦
    Metric.cthickening_mono (by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact div_le_one_of_le₀ hk1 (by positivity)) S (huseq_cthick k)
  obtain ⟨u_star, _, φ, hφ_mono, hu_lim⟩ :=
    (hS_cpt.cthickening (r := 1)).tendsto_subseq huseq_in1
  have hu_star_S : u_star ∈ S := by
    rw [hS_cpt.isClosed.mem_iff_infDist_zero hS_ne]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) Metric.infDist_nonneg
    rw [zero_add]
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hu_lim) (ε / 2) (half_pos hε))
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ε)
    set k : ℕ := max N₁ N₂
    have hk_ge : (2 / ε : ℝ) < (φ k : ℝ) + 1 := by
      have h1 : (N₂ : ℝ) ≤ (φ k : ℝ) :=
        Nat.cast_le.mpr ((le_max_right N₁ N₂).trans (hφ_mono.id_le k))
      linarith
    have hinv_lt : 1 / ((φ k : ℝ) + 1) < ε / 2 := by
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      have h2 := (div_lt_iff₀ hε).mp hk_ge
      linarith
    have hdist1 : dist u_star (useq (φ k)) < ε / 2 := by
      rw [dist_comm]; exact hN₁ k (le_max_left N₁ N₂)
    have hdist2 : Metric.infDist (useq (φ k)) S ≤ 1 / ((φ k : ℝ) + 1) :=
      ENNReal.toReal_le_of_le_ofReal (by positivity)
        (Metric.mem_cthickening_iff.mp (huseq_cthick (φ k)))
    have htri := Metric.infDist_le_infDist_add_dist (x := u_star) (y := useq (φ k)) (s := S)
    linarith
  obtain ⟨δ₁, hδ₁_pos, hthick₁⟩ :=
    hS_cpt.exists_thickening_subset_open (isOpen_omegaDualCone C) hS_sub
  set W₁ : Set (Metric.sphere (0 : E) 1) := Metric.cthickening (δ₁ / 2) S
  have hW₁_cpt : IsCompact W₁ := hS_cpt.cthickening
  have hW₁_ne : W₁.Nonempty := hS_ne.mono (Metric.self_subset_cthickening _)
  have hW₁_sub : W₁ ⊆ omegaDualCone C :=
    (Metric.cthickening_subset_thickening (δ₁ := ⟨δ₁ / 2, (half_pos hδ₁_pos).le⟩)
      (half_lt_self hδ₁_pos) S).trans hthick₁
  obtain ⟨a, ha_pos, ha_bound⟩ :=
    exists_pos_mul_norm_le_neg_inner_of_isCompact_subset_omegaDualCone hW₁_cpt hW₁_sub
  have hcont_h : ContinuousOn (fun u : Metric.sphere (0 : E) 1 ↦ absPseudoSupportFun K₀ u.1) W₁ :=
    (continuousOn_absPseudoSupportFun hK₀.nonempty hK₀.subset).comp
      continuous_subtype_val.continuousOn fun _ hu ↦ hW₁_sub hu
  obtain ⟨u_max, _, hmax_W₁⟩ := hW₁_cpt.exists_isMaxOn hW₁_ne hcont_h
  set M : ℝ := absPseudoSupportFun K₀ u_max.1
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (2 / δ₁)
  have hx_bdd : ∀ k ≥ N₃, xseq (φ k) ∈ Metric.closedBall (0 : E) (M / a) := by
    intro k hk
    have hk_gt : 2 / δ₁ < (φ k : ℝ) + 1 := by
      have h1 : (N₃ : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hk.trans (hφ_mono.id_le k))
      linarith
    have hle_δ : 1 / ((φ k : ℝ) + 1) ≤ δ₁ / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      have h2 := (div_lt_iff₀ hδ₁_pos).mp hk_gt
      linarith
    have huW₁ : useq (φ k) ∈ W₁ := Metric.cthickening_mono hle_δ S (huseq_cthick (φ k))
    have hxK₀ : xseq (φ k) ∈ K₀ := hK₀.isClosed.frontier_subset (hxseq_rev (φ k)).1
    have h1 : a * ‖xseq (φ k)‖ ≤ -⟪xseq (φ k), (useq (φ k)).1⟫ :=
      ha_bound (xseq (φ k)) (hK₀.subset hxK₀) (useq (φ k)) huW₁
    have h2 : -⟪xseq (φ k), (useq (φ k)).1⟫ = absPseudoSupportFun K₀ (useq (φ k)).1 := by
      rw [absPseudoSupportFun_def, huseq_eq (φ k)]
    have h3 : absPseudoSupportFun K₀ (useq (φ k)).1 ≤ M := hmax_W₁ huW₁
    rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀' ha_pos]
    linarith
  obtain ⟨x_star, _, ψ, hψ_mono, hx_lim⟩ :=
    (isCompact_closedBall (0 : E) (M / a)).tendsto_subseq (fun k ↦ hx_bdd (k + N₃) (by omega))
  have hx_fr : x_star ∈ frontier K₀ :=
    isClosed_frontier.mem_of_tendsto hx_lim (Eventually.of_forall fun k ↦
      (hxseq_rev (φ (ψ k + N₃))).1)
  have hu_lim' : Tendsto (fun k ↦ useq (φ (ψ k + N₃))) atTop (nhds u_star) :=
    hu_lim.comp ((tendsto_add_atTop_nat N₃).comp hψ_mono.tendsto_atTop)
  have hinner_lim : Tendsto (fun k ↦ ⟪xseq (φ (ψ k + N₃)), (useq (φ (ψ k + N₃))).1⟫) atTop
      (nhds ⟪x_star, u_star.1⟫) :=
    hx_lim.inner (continuous_subtype_val.continuousAt.tendsto.comp hu_lim')
  have hsupp_lim : Tendsto (fun k ↦ pseudoSupportFun K₀ (useq (φ (ψ k + N₃))).1) atTop
      (nhds (pseudoSupportFun K₀ u_star.1)) := by
    have hcont_p : ContinuousOn (fun u : Metric.sphere (0 : E) 1 ↦ pseudoSupportFun K₀ u.1)
        (omegaDualCone C) := by
      have h1 : (fun u : Metric.sphere (0 : E) 1 ↦ pseudoSupportFun K₀ u.1) =
          fun u ↦ -absPseudoSupportFun K₀ u.1 := funext fun u ↦ by
        rw [absPseudoSupportFun_def, neg_neg]
      rw [h1]
      exact ((continuousOn_absPseudoSupportFun hK₀.nonempty hK₀.subset).comp
        continuous_subtype_val.continuousOn fun _ hu ↦ hu).neg
    exact (hcont_p.continuousWithinAt (hS_sub hu_star_S)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim'
        (Eventually.of_forall fun k ↦ hW₁_sub (by
          have hk_gt : 2 / δ₁ < (φ (ψ k + N₃) : ℝ) + 1 := by
            have h1 : (N₃ : ℝ) ≤ (φ (ψ k + N₃) : ℝ) :=
              Nat.cast_le.mpr ((by omega : N₃ ≤ ψ k + N₃).trans (hφ_mono.id_le _))
            linarith
          have hle_δ : 1 / ((φ (ψ k + N₃) : ℝ) + 1) ≤ δ₁ / 2 := by
            rw [div_le_div_iff₀ (by positivity) two_pos]
            have h2 := (div_lt_iff₀ hδ₁_pos).mp hk_gt
            linarith
          exact Metric.cthickening_mono hle_δ S (huseq_cthick (φ (ψ k + N₃))))))
  have heq_star : ⟪x_star, u_star.1⟫ = pseudoSupportFun K₀ u_star.1 :=
    tendsto_nhds_unique hinner_lim (hsupp_lim.congr' (Eventually.of_forall fun k ↦
      (huseq_eq (φ (ψ k + N₃))).symm))
  have hx_star_lt : x_star ∈ {y : E | ⟪y, v⟫ < t} :=
    hrev₀ ⟨hx_fr, u_star, hu_star_S, heq_star⟩
  have hopen_hs : IsOpen {y : E | ⟪y, v⟫ < t} :=
    isOpen_lt (continuous_id.inner continuous_const) continuous_const
  obtain ⟨k₀, hk₀⟩ :=
    eventually_atTop.mp (hx_lim.eventually (hopen_hs.mem_nhds hx_star_lt))
  exact hxseq_not (φ (ψ k₀ + N₃)) (hk₀ k₀ le_rfl)

/-- **Lemma 7** (`\label{L3.7}`): let $\omega \subset \Omega_{C^\circ}$ be a Borel set with
compact closure in $\Omega_{C^\circ}$ such that $\bm{x}_{K_0}(\mathrm{cl}\,\omega) \subset
\{y \in E : \langle y, v \rangle < t\}$ and $V_{K_0}^\Theta(\partial\omega) = 0$.
If $K_j \cap C^-(t) \to K_0 \cap C^-(t)$ in Hausdorff distance, then
$V_{K_j}^\Theta \llcorner \omega \stackrel{w}{\to} V_{K_0}^\Theta \llcorner \omega$. -/
theorem tendsto_restrict_weightedConeVolumeMeasure_of_frontier_eq_zero
    {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {v : E} (hv : -v ∈ interior (polarCone C : Set E))
    {ω : Set (omegaDualCone C)} (hω_meas : MeasurableSet ω)
    (hω_cpt : IsCompact (closure (coeDualSet C ω)))
    (hω_sub : closure (coeDualSet C ω) ⊆ omegaDualCone C)
    {Kseq : ℕ → Set E} {K₀ : Set E}
    (hKseq : ∀ j, IsCPseudoCone C (Kseq j)) (hK₀ : IsCPseudoCone C K₀)
    {t : ℝ}
    (hrev₀ : revSphericalImage K₀ (closure (coeDualSet C ω)) ⊆ {y : E | ⟪y, v⟫ < t})
    (hcap_seq : ∀ j, (Kseq j ∩ coneCap C v t).Nonempty)
    (hcap₀ : (K₀ ∩ coneCap C v t).Nonempty)
    (hhd : Tendsto (fun j ↦ hausdorffDist (Kseq j ∩ coneCap C v t) (K₀ ∩ coneCap C v t))
      atTop (nhds 0))
    {Θ : E → ℝ} {q : ℝ} (hΘ : IsWeightDensity C q Θ)
    (hbdry_zero : weightedConeVolumeMeasure C K₀ Θ (frontier ω) = 0) :
    Tendsto
      (fun j ↦ mkFiniteMeasure' ((weightedConeVolumeMeasure C (Kseq j) Θ).restrict ω)
        (have := isFiniteMeasure_weightedConeVolumeMeasure hsal hint (hKseq j) hΘ
         isFiniteMeasureRestrict _ _))
      atTop
      (nhds (mkFiniteMeasure' ((weightedConeVolumeMeasure C K₀ Θ).restrict ω)
        (have := isFiniteMeasure_weightedConeVolumeMeasure hsal hint hK₀ hΘ
         isFiniteMeasureRestrict _ _))) := by
  have : Nontrivial E := nontrivial_of_isPseudoCone' hK₀.isPseudoCone
  have hn1 : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  rcases ω.eq_empty_or_nonempty with rfl | hω_ne
  · simp only [Measure.restrict_empty]
    exact tendsto_const_nhds
  set S : Set (Metric.sphere (0 : E) 1) := closure (coeDualSet C ω)
  have hS_ne : S.Nonempty := (hω_ne.image _).mono subset_closure
  obtain ⟨δ₁, hδ₁_pos, hthick_sub⟩ :=
    hω_cpt.exists_thickening_subset_open (isOpen_omegaDualCone C) hω_sub
  obtain ⟨δ₂, hδ₂_pos, hrev_cthick⟩ :=
    exists_cthickening_revSphericalImage_subset_openHalfspace hK₀ hS_ne hω_cpt hω_sub hrev₀
  set δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  set ϖ : Set (Metric.sphere (0 : E) 1) := Metric.cthickening (δ / 2) S
  have hϖ_cpt : IsCompact ϖ := hω_cpt.cthickening
  have hϖ_ne : ϖ.Nonempty := hS_ne.mono (Metric.self_subset_cthickening _)
  have hϖ_sub : ϖ ⊆ omegaDualCone C :=
    (Metric.cthickening_subset_thickening (δ₁ := ⟨δ / 2, (half_pos hδ_pos).le⟩)
      (lt_of_lt_of_le (half_lt_self hδ_pos) (min_le_left _ _)) S).trans hthick_sub
  have hS_int_ϖ : S ⊆ interior ϖ := by
    have hsub : Metric.thickening (δ / 2) S ⊆ ϖ :=
      Metric.thickening_subset_cthickening (δ / 2) S
    have hopen : IsOpen (Metric.thickening (δ / 2) S) := Metric.isOpen_thickening
    exact (Metric.self_subset_thickening (half_pos hδ_pos) S).trans
      (hopen.interior_eq ▸ interior_mono hsub)
  have hrev_ϖ : revSphericalImage K₀ ϖ ⊆ {y : E | ⟪y, v⟫ < t} := by
    intro x ⟨hx_fr, u, hu, heq⟩
    exact hrev_cthick ⟨hx_fr, u, Metric.cthickening_mono
      (le_trans (half_lt_self hδ_pos).le (min_le_right _ _)) S hu, heq⟩
  have htrunc_lim : TendstoPseudoCone C v
      (fun j ↦ coneTrunc C ϖ (Kseq j)) (coneTrunc C ϖ K₀) :=
    tendsto_coneTrunc_of_cap hint hv hϖ_ne hϖ_cpt hϖ_sub hKseq hK₀
      hrev_ϖ hcap_seq hcap₀ hhd
  have hV_trunc_lim := tendsto_weightedConeVolumeMeasure_of_isCDetermined hsal hint hv
    hϖ_ne hϖ_cpt hϖ_sub (fun j ↦ isCDetermined_coneTrunc hϖ_ne hϖ_sub (hKseq j))
    (isCDetermined_coneTrunc hϖ_ne hϖ_sub hK₀) hΘ htrunc_lim
  have hmeas_eq : ∀ {K : Set E} (hK : IsCPseudoCone C K) {B : Set (omegaDualCone C)},
      MeasurableSet B → B ⊆ closure ω →
      weightedConeVolumeMeasure C (coneTrunc C ϖ K) Θ B =
        weightedConeVolumeMeasure C K Θ B := by
    intro K hK B hB_meas hB_sub
    have hB_int : coeDualSet C B ⊆ interior ϖ := by
      refine (Set.image_mono hB_sub).trans ?_
      exact (image_closure_subset_closure_image continuous_subtype_val).trans hS_int_ϖ
    have hstar_eq : coneStarSet C (coneTrunc C ϖ K) (coeDualSet C B) =
        coneStarSet C K (coeDualSet C B) := by
      ext y
      simp only [mem_coneStarSet, nuPreimage_coneTrunc_eq_of_subset_interior hK hϖ_sub hB_int]
    rw [weightedConeVolumeMeasure_apply hn1 hint
        (isCPseudoCone_coneTrunc hϖ_ne hϖ_sub hK) Θ hB_meas,
      weightedConeVolumeMeasure_apply hn1 hint hK Θ hB_meas,
      hstar_eq]
  have hbdry_trunc : weightedConeVolumeMeasure C (coneTrunc C ϖ K₀) Θ (frontier ω) = 0 := by
    rw [hmeas_eq hK₀ isClosed_frontier.measurableSet frontier_subset_closure, hbdry_zero]
  have hrest_trunc := tendsto_restrict_of_frontier_eq_zero hV_trunc_lim hω_meas hbdry_trunc
  have h_rhs :
      (mkFiniteMeasure' ((weightedConeVolumeMeasure C (coneTrunc C ϖ K₀) Θ).restrict ω)
        (have := isFiniteMeasure_weightedConeVolumeMeasure hsal hint
          (isCPseudoCone_coneTrunc hϖ_ne hϖ_sub hK₀) hΘ
         isFiniteMeasureRestrict _ _)) =
      (mkFiniteMeasure' ((weightedConeVolumeMeasure C K₀ Θ).restrict ω)
        (have := isFiniteMeasure_weightedConeVolumeMeasure hsal hint hK₀ hΘ
         isFiniteMeasureRestrict _ _)) := by
    ext A hA
    change (weightedConeVolumeMeasure C (coneTrunc C ϖ K₀) Θ).restrict ω A =
      (weightedConeVolumeMeasure C K₀ Θ).restrict ω A
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
    exact hmeas_eq hK₀ (hA.inter hω_meas) (Set.inter_subset_right.trans subset_closure)
  rw [← h_rhs]
  refine hrest_trunc.congr fun j ↦ ?_
  ext A hA
  change (weightedConeVolumeMeasure C (coneTrunc C ϖ (Kseq j)) Θ).restrict ω A =
    (weightedConeVolumeMeasure C (Kseq j) Θ).restrict ω A
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
  exact hmeas_eq (hKseq j) (hA.inter hω_meas) (Set.inter_subset_right.trans subset_closure)

end LocalWeakConvergence

end Papers.arxiv_2407_05095
