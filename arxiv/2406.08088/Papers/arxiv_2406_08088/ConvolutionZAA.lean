module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Chávez, Lenin Quiñones Huatangari,
   "Vector valued piecewise continuous almost automorphic functions and some consequences",
   arXiv:2406.08088, https://arxiv.org/abs/2406.08088, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128768. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FunctionalSpaces.AlmostAutomorphicSpaces
public import PaperLib.InformationTheory.Entropy.HeatFlow
public import Papers.arxiv_2406_08088.ZAlmostAutomorphic
public import Papers.arxiv_2406_08088.AsymptoticZAA
public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.PDE.HeatKernel.Basic

/-!
# Convolution Products on $\mathbb{Z}$-Almost Automorphic Spaces and the 1D Heat Equation

This module formalizes Section 3.4 and Section 4.4 of Chávez and Quiñones Huatangari (2025,
`arXiv:2406.08088`) under standard Lean axioms:

1. **Measurability of piecewise continuous functions**:
   `IsPiecewiseContinuousZ.measurable`, `IsPiecewiseContinuousZ.stronglyMeasurable`,
   `IsPiecewiseContinuousZ.aestronglyMeasurable`, and their half-line counterparts
   `IsPiecewiseContinuousZNonneg.measurableOn_Ici` and
   `IsPiecewiseContinuousZNonneg.aestronglyMeasurable_Ici`.
2. **Convolution invariance of $\mathbb{Z}AA(\mathbb{R}; E)$ (`THF1` and `THF2`)**:
   For $\Phi \in L^1(\mathbb{R}; \mathbb{R})$ and bounded $f \in \mathbb{Z}AA(\mathbb{R}; E)$,
   `convOp Φ f` is continuous on $\mathbb{R}$, norm-bounded by
   $\|\Phi\|_{L^1} \cdot \sup_s \|f(s)\|$, and bounded $\mathbb{Z}$-almost automorphic
   (`isBoundedZAlmostAutomorphic_conv`). For $\Phi \in L^1([0, \infty); \mathbb{R})$, the causal
   convolution `causalConvOp Φ f` likewise preserves bounded $\mathbb{Z}$-almost automorphy
   (`isBoundedZAlmostAutomorphic_causalConv`).
3. **Volterra convolutions on $\mathbb{Z}AAA(\mathbb{R}^+; E)$ (`THF201` and operator corollary)**:
   Every $\Phi \in L^1([0, \infty); \mathbb{R})$ automatically satisfies the tail and sliding-window
   decay assumptions (`integrableOn_Ici_satisfies_volterra_decay`), and the scalar and
   operator-valued Volterra convolutions `volterraConvOp` and `opVolterraConvOp` preserve bounded
   asymptotic $\mathbb{Z}$-almost automorphy.
4. **1D Cauchy heat equation (`lastthhh`)**:
   For a bounded continuous $\mathbb{Z}$-almost automorphic initial datum $u_0$,
   `TauCeti.heatCauchyPotential u₀` solves the 1D heat equation on $(0, \infty) \times \mathbb{R}$,
   is jointly continuous on $\mathbb{R} \times \mathbb{R}$ attaining $u(0) = u_0$, and has each
   positive time slice $u(t, \cdot)$ continuous, bounded $\mathbb{Z}$-almost automorphic, and
   compact almost automorphic (`heatCauchyPotential_isBoundedZAA_solution`).
-/

public section

open Filter MeasureTheory Set Topology AlmostAutomorphic

namespace Papers.arxiv_2406_08088

/-! ### Measurability of Piecewise Continuous Functions -/

section Measurability

private lemma not_continuousAt_subset_int_of_isPiecewiseContinuousZ {E : Type*}
    [TopologicalSpace E] {f : ℝ → E} (hf : IsPiecewiseContinuousZ f) :
    {t : ℝ | ¬ ContinuousAt f t} ⊆ Set.range ((↑) : ℤ → ℝ) := by
  intro t ht
  by_contra hnot
  have hmem : t ∈ Ico ((⌊t⌋ : ℤ) : ℝ) (((⌊t⌋ : ℤ) : ℝ) + 1) :=
    ⟨Int.floor_le t, Int.lt_floor_add_one t⟩
  have hlt : ((⌊t⌋ : ℤ) : ℝ) < t := lt_of_le_of_ne hmem.1 (fun h ↦ hnot ⟨⌊t⌋, h⟩)
  have hcont_on : ContinuousOn f (Ico ((⌊t⌋ : ℤ) : ℝ) (((⌊t⌋ : ℤ) : ℝ) + 1)) :=
    (isPiecewiseContinuousZ_iff.mp hf).1 ⌊t⌋
  have hnhds : Ico ((⌊t⌋ : ℤ) : ℝ) (((⌊t⌋ : ℤ) : ℝ) + 1) ∈ 𝓝 t :=
    Filter.mem_of_superset (Ioo_mem_nhds hlt hmem.2) Ioo_subset_Ico_self
  exact ht (hcont_on.continuousAt hnhds)

/-- Every function in `PC_ℤ(ℝ; E)` has at most countably many points of discontinuity (contained
in `ℤ`), hence is Borel measurable whenever `E` carries a Borel measurable space. -/
theorem IsPiecewiseContinuousZ.measurable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] {f : ℝ → E} (hf : IsPiecewiseContinuousZ f) : Measurable f :=
  measurable_of_countable_not_continuousAt
    ((Set.countable_range ((↑) : ℤ → ℝ)).mono
      (not_continuousAt_subset_int_of_isPiecewiseContinuousZ hf))

/-- Every function in `PC_ℤ(ℝ; E)` into a normed space is strongly measurable with respect to the
Borel σ-algebra on `ℝ`. -/
theorem IsPiecewiseContinuousZ.stronglyMeasurable {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : IsPiecewiseContinuousZ f) : StronglyMeasurable f :=
  MeasureTheory.StronglyMeasurable.of_countable_not_continuousAt
    ((Set.countable_range ((↑) : ℤ → ℝ)).mono
      (not_continuousAt_subset_int_of_isPiecewiseContinuousZ hf))

/-- Every function in `PC_ℤ(ℝ; E)` into a normed space is a.e. strongly measurable with respect to
Lebesgue measure `volume` on `ℝ`. -/
theorem IsPiecewiseContinuousZ.aestronglyMeasurable {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : IsPiecewiseContinuousZ f) :
    AEStronglyMeasurable f (volume : Measure ℝ) :=
  hf.stronglyMeasurable.aestronglyMeasurable

/-- Extending `f ∈ PC_ℤ(ℝ⁺; E)` by `0` on `(-∞, 0)` produces a function in `PC_ℤ(ℝ; E)`. -/
private noncomputable def cutNonneg {E : Type*} [Zero E] (f : ℝ → E) : ℝ → E :=
  (Ici (0 : ℝ)).indicator f

private lemma isPiecewiseContinuousZ_cutNonneg {E : Type*} [TopologicalSpace E] [Zero E]
    {f : ℝ → E} (hf : IsPiecewiseContinuousZNonneg f) :
    IsPiecewiseContinuousZ (cutNonneg f) := by
  rw [isPiecewiseContinuousZ_iff]
  refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
  · obtain hm | hm := le_or_gt (0 : ℤ) m
    · rw [← Int.toNat_of_nonneg hm, Int.cast_natCast]
      exact ((isPiecewiseContinuousZNonneg_iff.mp hf).1 m.toNat).congr fun t ht ↦ by
        simp [cutNonneg, (Nat.cast_nonneg m.toNat).trans ht.1]
    · have hm1 : (m : ℝ) + 1 ≤ 0 := by exact_mod_cast Int.add_one_le_iff.mpr hm
      exact (continuousOn_const (c := (0 : E))).congr fun t ht ↦ by
        simp [cutNonneg, (by linarith [ht.2] : ¬(0 ≤ t))]
  · obtain hm | hm := le_or_gt (1 : ℤ) m
    · have hn1 : 1 ≤ m.toNat := by omega
      obtain ⟨l, hl⟩ := (isPiecewiseContinuousZNonneg_iff.mp hf).2 m.toNat hn1
      rw [← Int.toNat_of_nonneg (by omega : 0 ≤ m), Int.cast_natCast]
      refine ⟨l, hl.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < m.toNat)] with t ht
      simp [cutNonneg, ht.1.le]
    · have hm0 : (m : ℝ) ≤ 0 := by exact_mod_cast Int.le_of_lt_add_one (by omega)
      refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ico_mem_nhdsLT (by linarith : (m : ℝ) - 1 < (m : ℝ))] with t ht
      simp [cutNonneg, (by linarith [ht.2] : ¬(0 ≤ t))]

/-- For `f ∈ PC_ℤ(ℝ⁺; E)` into a Borel space, the indicator `(Set.Ici 0).indicator f` is Borel
measurable on `ℝ`. -/
theorem IsPiecewiseContinuousZNonneg.measurableOn_Ici {E : Type*} [TopologicalSpace E]
    [Zero E] [MeasurableSpace E] [BorelSpace E] {f : ℝ → E}
    (hf : IsPiecewiseContinuousZNonneg f) : Measurable ((Ici (0 : ℝ)).indicator f) :=
  (isPiecewiseContinuousZ_cutNonneg hf).measurable

/-- Every function in `PC_ℤ(ℝ⁺; E)` into a normed space is a.e. strongly measurable on
`[0, ∞)`. -/
theorem IsPiecewiseContinuousZNonneg.aestronglyMeasurable_Ici {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : IsPiecewiseContinuousZNonneg f) :
    AEStronglyMeasurable f ((volume : Measure ℝ).restrict (Ici (0 : ℝ))) :=
  (aestronglyMeasurable_indicator_iff measurableSet_Ici).mp
    (isPiecewiseContinuousZ_cutNonneg hf).aestronglyMeasurable

/-- Every bounded `ℤ`-almost automorphic function is a.e. strongly measurable on `ℝ`. -/
theorem IsBoundedZAlmostAutomorphic.aestronglyMeasurable {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : IsBoundedZAlmostAutomorphic f) :
    AEStronglyMeasurable f (volume : Measure ℝ) :=
  hf.isZAlmostAutomorphic.isPiecewiseContinuousZ.aestronglyMeasurable

/-- Every bounded asymptotically `ℤ`-almost automorphic function is a.e. strongly measurable on
`[0, ∞)`. -/
theorem IsBoundedAsymptoticallyZAlmostAutomorphic.aestronglyMeasurable_Ici {E : Type*}
    [NormedAddCommGroup E] {f : ℝ → E} (hf : IsBoundedAsymptoticallyZAlmostAutomorphic f) :
    AEStronglyMeasurable f ((volume : Measure ℝ).restrict (Ici (0 : ℝ))) := by
  obtain ⟨g, h, hg, hh, hfg⟩ := isBoundedAsymptoticallyZAlmostAutomorphic_iff.mp hf
  have hsum : AEStronglyMeasurable (fun t ↦ g t + h t)
      ((volume : Measure ℝ).restrict (Ici (0 : ℝ))) :=
    (hg.aestronglyMeasurable.mono_measure Measure.restrict_le_self).add
      hh.isPiecewiseContinuousZNonneg.aestronglyMeasurable_Ici
  refine hsum.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  exact (hfg t ht).symm

end Measurability

/-! ### Shared Operator-Kernel Convolution Helpers -/

section OperatorKernelHelpers

private lemma aestronglyMeasurable_of_pointwise_tendsto_pcZ {E : Type*}
    [NormedAddCommGroup E] {f ftilde : ℝ → E}
    (hf_ae : AEStronglyMeasurable f (volume : Measure ℝ)) {s : ℕ → ℤ}
    (hlim : ∀ t : ℝ, Tendsto (fun n ↦ f (t + s n)) atTop (𝓝 (ftilde t))) :
    AEStronglyMeasurable ftilde (volume : Measure ℝ) := by
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ ?_) (Filter.Eventually.of_forall hlim)
  exact hf_ae.comp_quasiMeasurePreserving
    (measurePreserving_add_right volume (s n : ℝ)).quasiMeasurePreserving

private lemma aestronglyMeasurable_clm_eval {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {μ : Measure ℝ}
    {K : ℝ → (E →L[𝕜] E)} (hK_ae : ∀ x : E, AEStronglyMeasurable (fun η ↦ K η x) μ)
    {v : ℝ → E} (hv_ae : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun η : ℝ ↦ K η (v η)) μ := by
  let v' := hv_ae.mk v
  have hv'_sm : StronglyMeasurable v' := hv_ae.stronglyMeasurable_mk
  have hv_eq : v =ᵐ[μ] v' := hv_ae.ae_eq_mk
  have h_approx : ∀ n : ℕ, AEStronglyMeasurable (fun η : ℝ ↦ K η (hv'_sm.approx n η)) μ := by
    intro n
    have h_eq : (fun η : ℝ ↦ K η (hv'_sm.approx n η)) = fun η ↦
        ∑ x ∈ (hv'_sm.approx n).range,
          (hv'_sm.approx n ⁻¹' {x}).indicator (fun ξ ↦ K ξ x) η := by
      ext η
      rw [Finset.sum_eq_single (hv'_sm.approx n η)]
      · simp
      · intro x _ hne
        simp [Set.indicator_of_notMem, Ne.symm hne]
      · intro hnot
        exact absurd (SimpleFunc.mem_range_self _ _) hnot
    rw [h_eq]
    exact Finset.aestronglyMeasurable_fun_sum _ fun x _ ↦
      (hK_ae x).indicator ((hv'_sm.approx n).measurableSet_fiber x)
  have h_lim : ∀ᵐ η ∂μ, Tendsto (fun n : ℕ ↦ K η (hv'_sm.approx n η)) atTop (𝓝 (K η (v' η))) :=
    Filter.Eventually.of_forall fun η ↦
      ((K η).continuous.tendsto _).comp (hv'_sm.tendsto_approx η)
  exact (aestronglyMeasurable_of_tendsto_ae atTop h_approx h_lim).congr
    (hv_eq.mono fun η hη ↦ congrArg (K η) hη.symm)

private lemma aestronglyMeasurable_clm_comp_sub {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {K : ℝ → (E →L[𝕜] E)}
    (hK_ae : ∀ x : E, AEStronglyMeasurable (fun η ↦ K η x) (volume : Measure ℝ)) {u : ℝ → E}
    (hu_ae : AEStronglyMeasurable u (volume : Measure ℝ)) (t : ℝ) :
    AEStronglyMeasurable (fun η : ℝ ↦ K η (u (t - η))) (volume : Measure ℝ) :=
  aestronglyMeasurable_clm_eval hK_ae (hu_ae.comp_quasiMeasurePreserving
    (Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving)

private lemma integrable_clm_comp_sub {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {K : ℝ → (E →L[𝕜] E)}
    (hK_ae : ∀ x : E, AEStronglyMeasurable (fun η ↦ K η x) (volume : Measure ℝ))
    {φ : ℝ → ℝ} (hφ : Integrable φ (volume : Measure ℝ))
    (hK_le : ∀ η : ℝ, ‖K η‖ ≤ φ η) {u : ℝ → E}
    (hu_ae : AEStronglyMeasurable u (volume : Measure ℝ)) {M : ℝ}
    (hu_bdd : ∀ s : ℝ, ‖u s‖ ≤ M) (t : ℝ) :
    Integrable (fun η : ℝ ↦ K η (u (t - η))) (volume : Measure ℝ) := by
  refine (hφ.mul_const (max M 0)).mono' (aestronglyMeasurable_clm_comp_sub hK_ae hu_ae t)
    (Filter.Eventually.of_forall fun η ↦ ?_)
  have hφ0 : 0 ≤ φ η := (norm_nonneg (K η)).trans (hK_le η)
  exact ((K η).le_opNorm (u (t - η))).trans
    (mul_le_mul (hK_le η) ((hu_bdd _).trans (le_max_left M 0)) (norm_nonneg _) hφ0)

private lemma continuous_opConv_kernel {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    {K : ℝ → (E →L[𝕜] E)}
    (hK_ae : ∀ x : E, AEStronglyMeasurable (fun η ↦ K η x) (volume : Measure ℝ))
    {φ : ℝ → ℝ} (hφ : Integrable φ (volume : Measure ℝ))
    (hK_le : ∀ η : ℝ, ‖K η‖ ≤ φ η) {g : ℝ → E}
    (hg_disc : {t : ℝ | ¬ ContinuousAt g t}.Countable)
    {M : ℝ} (hg_bdd : ∀ s : ℝ, ‖g s‖ ≤ M) :
    Continuous (fun t : ℝ ↦ ∫ η : ℝ, K η (g (t - η))) := by
  have hg_ae : AEStronglyMeasurable g (volume : Measure ℝ) :=
    (MeasureTheory.StronglyMeasurable.of_countable_not_continuousAt hg_disc).aestronglyMeasurable
  rw [continuous_iff_continuousAt]
  intro t₀
  refine MeasureTheory.continuousAt_of_dominated
    (bound := fun η : ℝ ↦ φ η * M) ?_ ?_ (hφ.mul_const M) ?_
  · exact Filter.Eventually.of_forall fun t ↦ aestronglyMeasurable_clm_comp_sub hK_ae hg_ae t
  · refine Filter.Eventually.of_forall fun t ↦ Filter.Eventually.of_forall fun η ↦ ?_
    have hφ0 : 0 ≤ φ η := (norm_nonneg (K η)).trans (hK_le η)
    exact ((K η).le_opNorm (g (t - η))).trans
      (mul_le_mul (hK_le η) (hg_bdd (t - η)) (norm_nonneg _) hφ0)
  · have hae : ∀ᵐ η : ℝ ∂(volume : Measure ℝ), ContinuousAt g (t₀ - η) := by
      rw [MeasureTheory.ae_iff]
      exact (hg_disc.preimage (Equiv.subLeft t₀).injective).measure_zero _
    filter_upwards [hae] with η hη
    have hsub : ContinuousAt (fun t : ℝ ↦ t - η) t₀ := continuousAt_id.sub continuousAt_const
    exact (K η).continuous.continuousAt.comp (ContinuousAt.comp hη (by simpa using hsub))

private lemma isBoundedZAA_opConv_kernel {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    {K : ℝ → (E →L[𝕜] E)}
    (hK_ae : ∀ x : E, AEStronglyMeasurable (fun η ↦ K η x) (volume : Measure ℝ))
    {φ : ℝ → ℝ} (hφ : Integrable φ (volume : Measure ℝ))
    (hK_le : ∀ η : ℝ, ‖K η‖ ≤ φ η) {f : ℝ → E}
    (hf : IsBoundedZAlmostAutomorphic f) :
    IsBoundedZAlmostAutomorphic (fun t : ℝ ↦ ∫ η : ℝ, K η (f (t - η))) := by
  let Lf : ℝ → E := fun t ↦ ∫ η : ℝ, K η (f (t - η))
  obtain ⟨Mf, hMf⟩ := isBounded_iff_forall_norm_le.mp hf.isBounded_range
  let Mf' := max Mf 0
  have hfM' : ∀ s : ℝ, ‖f s‖ ≤ Mf' := fun s ↦ (hMf _ ⟨s, rfl⟩).trans (le_max_left Mf 0)
  have hf_disc : {t : ℝ | ¬ ContinuousAt f t}.Countable :=
    (Set.countable_range ((↑) : ℤ → ℝ)).mono
      (not_continuousAt_subset_int_of_isPiecewiseContinuousZ
        hf.isZAlmostAutomorphic.isPiecewiseContinuousZ)
  have hpc : IsPiecewiseContinuousZ Lf :=
    isPiecewiseContinuousZ_of_continuous
      (continuous_opConv_kernel hK_ae hφ hK_le hf_disc hfM')
  have hbdd : Bornology.IsBounded (Set.range Lf) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨(∫ η : ℝ, φ η) * Mf', ?_⟩
    rintro _ ⟨t, rfl⟩
    have hle : ‖∫ η : ℝ, K η (f (t - η))‖ ≤ ∫ η : ℝ, φ η * Mf' := by
      refine norm_integral_le_of_norm_le (hφ.mul_const Mf') (Filter.Eventually.of_forall fun η ↦ ?_)
      have hφ0 : 0 ≤ φ η := (norm_nonneg (K η)).trans (hK_le η)
      exact ((K η).le_opNorm (f (t - η))).trans
        (mul_le_mul (hK_le η) (hfM' (t - η)) (norm_nonneg _) hφ0)
    simpa [integral_mul_const] using hle
  refine isBoundedZAlmostAutomorphic_iff.mpr ⟨isZAlmostAutomorphic_iff.mpr ⟨hpc, fun s' ↦ ?_⟩,
    hbdd⟩
  obtain ⟨ψ, hψ, ftilde, hlim, hft_bdd, _⟩ := hf.exists_ftilde_norm_iSup_eq s'
  obtain ⟨Mft, hMft⟩ := isBounded_iff_forall_norm_le.mp hft_bdd
  let M := max Mf' Mft
  have hfM : ∀ x : ℝ, ‖f x‖ ≤ M := fun x ↦ (hfM' x).trans (le_max_left _ _)
  have hftM : ∀ x : ℝ, ‖ftilde x‖ ≤ M := fun x ↦ (hMft _ ⟨x, rfl⟩).trans (le_max_right _ _)
  have hft_ae : AEStronglyMeasurable ftilde (volume : Measure ℝ) :=
    aestronglyMeasurable_of_pointwise_tendsto_pcZ hf.aestronglyMeasurable
      (fun t ↦ (hlim t).1)
  have h_dc : ∀ {u v : ℝ → E} (hu_ae : AEStronglyMeasurable u (volume : Measure ℝ))
      (huM : ∀ x : ℝ, ‖u x‖ ≤ M) {σ : ℕ → ℝ}
      (hσ : ∀ x : ℝ, Tendsto (fun n ↦ u (x + σ n)) atTop (𝓝 (v x))) (t : ℝ),
      Tendsto (fun n ↦ ∫ η : ℝ, K η (u (t + σ n - η))) atTop
        (𝓝 (∫ η : ℝ, K η (v (t - η)))) := by
    intro u v hu_ae huM σ hσ t
    refine tendsto_integral_of_dominated_convergence (fun η : ℝ ↦ φ η * M)
      (fun n ↦ aestronglyMeasurable_clm_comp_sub hK_ae hu_ae _) (hφ.mul_const M) ?_ ?_
    · intro n; refine Filter.Eventually.of_forall fun η ↦ ?_
      have hφ0 : 0 ≤ φ η := (norm_nonneg (K η)).trans (hK_le η)
      exact ((K η).le_opNorm _).trans (mul_le_mul (hK_le η) (huM _) (norm_nonneg _) hφ0)
    · refine Filter.Eventually.of_forall fun η ↦ ?_
      have hsub : (fun n : ℕ ↦ K η (u (t + σ n - η))) =
          fun n : ℕ ↦ K η (u ((t - η) + σ n)) := by ext n; ring_nf
      rw [hsub]
      exact ((K η).continuous.tendsto _).comp (hσ (t - η))
  refine ⟨ψ, hψ, fun t : ℝ ↦ ∫ η : ℝ, K η (ftilde (t - η)), fun t ↦ ⟨?_, ?_⟩⟩
  · exact h_dc hf.aestronglyMeasurable hfM (fun x ↦ (hlim x).1) t
  · simpa only [sub_eq_add_neg] using
      h_dc hft_ae hftM (fun x ↦ by simpa only [sub_eq_add_neg] using (hlim x).2) t

end OperatorKernelHelpers

/-! ### Section 3.4: Convolution Invariance on $\mathbb{Z}AA(\mathbb{R}; E)$ -/

section ConvolutionZAA

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Full-line convolution operator `(Φ * f)(t) = ∫ s : ℝ, Φ (t - s) • f s` for scalar kernel
`Φ : ℝ → ℝ` and vector-valued function `f : ℝ → E`. -/
noncomputable def convOp (Φ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) : E :=
  ∫ s : ℝ, Φ (t - s) • f s

/-- Definitional unfolding of `convOp`. -/
theorem convOp_def (Φ : ℝ → ℝ) (f : ℝ → E) :
    convOp Φ f = fun t : ℝ ↦ ∫ s : ℝ, Φ (t - s) • f s := by rfl

/-- Evaluation formula for `convOp`. -/
@[simp]
theorem convOp_apply (Φ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) :
    convOp Φ f t = ∫ s : ℝ, Φ (t - s) • f s := by rfl

/-- Substitution `s = t - η` in `convOp`: `∫ s, Φ (t - s) • f s = ∫ η, Φ η • f (t - η)`. -/
theorem convOp_eq_integral_sub (Φ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) :
    convOp Φ f t = ∫ η : ℝ, Φ η • f (t - η) := by
  rw [convOp_apply]
  have h : (∫ η : ℝ, Φ (t - (t - η)) • f (t - η)) = ∫ s : ℝ, Φ (t - s) • f s :=
    integral_sub_left_eq_self (fun s ↦ Φ (t - s) • f s) (volume : Measure ℝ) t
  simpa only [sub_sub_cancel] using h.symm

end Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def scalarToOpKernel (Φ : ℝ → ℝ) (η : ℝ) : E →L[ℝ] E :=
  Φ η • ContinuousLinearMap.id ℝ E

private lemma aestronglyMeasurable_scalarToOpKernel {Φ : ℝ → ℝ}
    (hΦ : Integrable Φ (volume : Measure ℝ)) :
    ∀ x : E, AEStronglyMeasurable (fun η ↦ scalarToOpKernel (E := E) Φ η x)
      (volume : Measure ℝ) :=
  fun _ ↦ hΦ.aestronglyMeasurable.smul aestronglyMeasurable_const

private lemma opNorm_scalarToOpKernel_le (Φ : ℝ → ℝ) (η : ℝ) :
    ‖scalarToOpKernel (E := E) Φ η‖ ≤ ‖Φ η‖ :=
  (ContinuousLinearMap.opNorm_smul_le (Φ η) (ContinuousLinearMap.id ℝ E)).trans
    ((mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)).trans_eq
      (mul_one _))

/-- Uniform supremum norm bound on `convOp Φ f` when `Φ ∈ L¹(ℝ; ℝ)` and `f` is bounded and
`ℤ`-almost automorphic. -/
theorem norm_convOp_le {Φ : ℝ → ℝ} (hΦ : Integrable Φ (volume : Measure ℝ)) {f : ℝ → E}
    (hf : IsBoundedZAlmostAutomorphic f) (t : ℝ) :
    ‖convOp Φ f t‖ ≤ (∫ s : ℝ, ‖Φ s‖) * (⨆ s : ℝ, ‖f s‖) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hf.isBounded_range
  have hf_bdd : BddAbove (Set.range fun s : ℝ ↦ ‖f s‖) :=
    ⟨M, by rintro _ ⟨s, rfl⟩; exact hM _ ⟨s, rfl⟩⟩
  let S := ⨆ s : ℝ, ‖f s‖
  rw [convOp_eq_integral_sub]
  have hle : ‖∫ η : ℝ, Φ η • f (t - η)‖ ≤ ∫ η : ℝ, ‖Φ η‖ * S := by
    refine norm_integral_le_of_norm_le (hΦ.norm.mul_const S)
      (Filter.Eventually.of_forall fun η ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (le_ciSup hf_bdd (t - η)) (abs_nonneg _)
  simpa [Real.norm_eq_abs, integral_mul_const] using hle

/-- If `f` is bounded and `ℤ`-almost automorphic and `Φ ∈ L¹(ℝ; ℝ)`, then `convOp Φ f` is
continuous on `ℝ` (strengthening `PC_ℤ(ℝ; E)` in Proposition `THF1`). -/
theorem continuous_convOp {Φ : ℝ → ℝ} (hΦ : Integrable Φ (volume : Measure ℝ)) {f : ℝ → E}
    (hf : IsBoundedZAlmostAutomorphic f) : Continuous (convOp Φ f) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hf.isBounded_range
  have h_eq : convOp Φ f = fun t : ℝ ↦ ∫ η : ℝ, scalarToOpKernel Φ η (f (t - η)) := by
    ext t; rw [convOp_eq_integral_sub]; simp [scalarToOpKernel]
  rw [h_eq]
  exact continuous_opConv_kernel (aestronglyMeasurable_scalarToOpKernel hΦ) hΦ.norm
    (opNorm_scalarToOpKernel_le Φ)
    ((Set.countable_range ((↑) : ℤ → ℝ)).mono
      (not_continuousAt_subset_int_of_isPiecewiseContinuousZ
        hf.isZAlmostAutomorphic.isPiecewiseContinuousZ))
    (fun s ↦ (hM _ ⟨s, rfl⟩).trans (le_max_left M 0))

/-- Therefore `convOp Φ f` belongs to `PC_ℤ(ℝ; E)` when `Φ ∈ L¹(ℝ; ℝ)` and `f` is bounded
`ℤ`-almost automorphic (Proposition `THF1(1)`). -/
theorem isPiecewiseContinuousZ_convOp {Φ : ℝ → ℝ} (hΦ : Integrable Φ (volume : Measure ℝ))
    {f : ℝ → E} (hf : IsBoundedZAlmostAutomorphic f) :
    IsPiecewiseContinuousZ (convOp Φ f) :=
  isPiecewiseContinuousZ_of_continuous (continuous_convOp hΦ hf)

/-- **Proposition `THF1`**: for `Φ ∈ L¹(ℝ; ℝ)`, the convolution operator `f ↦ convOp Φ f` maps
bounded `ℤ`-almost automorphic functions to bounded continuous `ℤ`-almost automorphic functions. -/
theorem isBoundedZAlmostAutomorphic_conv {Φ : ℝ → ℝ} (hΦ : Integrable Φ (volume : Measure ℝ))
    {f : ℝ → E} (hf : IsBoundedZAlmostAutomorphic f) :
    IsBoundedZAlmostAutomorphic (convOp Φ f) := by
  have h_eq : convOp Φ f = fun t : ℝ ↦ ∫ η : ℝ, scalarToOpKernel Φ η (f (t - η)) := by
    ext t; rw [convOp_eq_integral_sub]; simp [scalarToOpKernel]
  rw [h_eq]
  exact isBoundedZAA_opConv_kernel (aestronglyMeasurable_scalarToOpKernel hΦ) hΦ.norm
    (opNorm_scalarToOpKernel_le Φ) hf

section CausalDefs

/-- Causal convolution operator `(L f)(t) = ∫ s in Set.Iic t, Φ (t - s) • f s` for a half-line
kernel `Φ ∈ L¹([0, ∞); ℝ)`. -/
noncomputable def causalConvOp (Φ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) : E :=
  ∫ s in Iic t, Φ (t - s) • f s

/-- Definitional unfolding of `causalConvOp`. -/
theorem causalConvOp_def (Φ : ℝ → ℝ) (f : ℝ → E) :
    causalConvOp Φ f = fun t : ℝ ↦ ∫ s in Iic t, Φ (t - s) • f s := by rfl

/-- Evaluation formula for `causalConvOp`. -/
@[simp]
theorem causalConvOp_apply (Φ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) :
    causalConvOp Φ f t = ∫ s in Iic t, Φ (t - s) • f s := by rfl

end CausalDefs

/-- Causal convolution on `(-∞, t]` equals full-line convolution against the indicator kernel
`Set.indicator (Set.Ici 0) Φ`. -/
theorem causalConvOp_eq_convOp_indicator (Φ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) :
    causalConvOp Φ f t = convOp ((Ici (0 : ℝ)).indicator Φ) f t := by
  rw [causalConvOp_apply, convOp_apply, ← integral_indicator measurableSet_Iic]
  congr 1; ext s
  by_cases hs : s ≤ t
  · simp [Set.indicator_of_mem, hs, sub_nonneg.mpr hs]
  · simp [Set.indicator_of_notMem, hs, (by linarith : ¬(0 ≤ t - s))]

/-- Continuity of the causal convolution `causalConvOp Φ f` when `Φ ∈ L¹([0, ∞); ℝ)` and `f` is
bounded `ℤ`-almost automorphic. -/
theorem continuous_causalConvOp {Φ : ℝ → ℝ} (hΦ : IntegrableOn Φ (Ici (0 : ℝ)))
    {f : ℝ → E} (hf : IsBoundedZAlmostAutomorphic f) :
    Continuous (causalConvOp Φ f) := by
  rw [show causalConvOp Φ f = convOp ((Ici (0 : ℝ)).indicator Φ) f from
    funext (causalConvOp_eq_convOp_indicator Φ f)]
  exact continuous_convOp (hΦ.integrable_indicator measurableSet_Ici) hf

/-- **Proposition `THF2`**: for `Φ ∈ L¹([0, ∞); ℝ)`, the causal convolution operator `causalConvOp`
leaves invariant the space of bounded `ℤ`-almost automorphic functions. -/
theorem isBoundedZAlmostAutomorphic_causalConv {Φ : ℝ → ℝ} (hΦ : IntegrableOn Φ (Ici (0 : ℝ)))
    {f : ℝ → E} (hf : IsBoundedZAlmostAutomorphic f) :
    IsBoundedZAlmostAutomorphic (causalConvOp Φ f) := by
  rw [show causalConvOp Φ f = convOp ((Ici (0 : ℝ)).indicator Φ) f from
    funext (causalConvOp_eq_convOp_indicator Φ f)]
  exact isBoundedZAlmostAutomorphic_conv (hΦ.integrable_indicator measurableSet_Ici) hf

end ConvolutionZAA

/-! ### Section 3.4: Volterra Convolutions on $\mathbb{Z}AAA(\mathbb{R}^+; E)$ -/

section VolterraZAAA

section VolterraDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Scalar Volterra convolution operator `(L f)(t) = ∫ s in Set.Ioc 0 t, Φ (t - s) • f s` for
`t ≥ 0` and `0` for `t < 0`. -/
noncomputable def volterraConvOp (Φ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) : E :=
  if 0 ≤ t then ∫ s in Ioc 0 t, Φ (t - s) • f s else 0

/-- Definitional unfolding of `volterraConvOp`. -/
theorem volterraConvOp_def (Φ : ℝ → ℝ) (f : ℝ → E) :
    volterraConvOp Φ f = fun t : ℝ ↦ if 0 ≤ t then ∫ s in Ioc 0 t, Φ (t - s) • f s else 0 := by
  rfl

/-- Evaluation formula for `volterraConvOp` at `t ≥ 0`. -/
@[simp]
theorem volterraConvOp_apply_nonneg (Φ : ℝ → ℝ) (f : ℝ → E) {t : ℝ} (ht : 0 ≤ t) :
    volterraConvOp Φ f t = ∫ s in Ioc 0 t, Φ (t - s) • f s := by
  change (if 0 ≤ t then ∫ s in Ioc 0 t, Φ (t - s) • f s else 0) = _
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]

/-- Evaluation formula for `volterraConvOp` at `t < 0`. -/
@[simp]
theorem volterraConvOp_apply_neg (Φ : ℝ → ℝ) (f : ℝ → E) {t : ℝ} (ht : t < 0) :
    volterraConvOp Φ f t = 0 := by
  change (if 0 ≤ t then ∫ s in Ioc 0 t, Φ (t - s) • f s else 0) = 0
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht))]

/-- Operator-valued Volterra convolution operator `(L f)(t) = ∫ s in Set.Ioc 0 t, R (t - s) (f s)`
for `t ≥ 0` and `0` for `t < 0`. -/
noncomputable def opVolterraConvOp {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    (R : ℝ → (E →L[𝕜] E)) (f : ℝ → E) (t : ℝ) : E :=
  if 0 ≤ t then ∫ s in Ioc 0 t, R (t - s) (f s) else 0

/-- Definitional unfolding of `opVolterraConvOp`. -/
theorem opVolterraConvOp_def {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    (R : ℝ → (E →L[𝕜] E)) (f : ℝ → E) :
    opVolterraConvOp R f = fun t : ℝ ↦ if 0 ≤ t then ∫ s in Ioc 0 t, R (t - s) (f s) else 0 := by
  rfl

/-- Evaluation formula for `opVolterraConvOp` at `t ≥ 0`. -/
@[simp]
theorem opVolterraConvOp_apply_nonneg {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    (R : ℝ → (E →L[𝕜] E)) (f : ℝ → E) {t : ℝ} (ht : 0 ≤ t) :
    opVolterraConvOp R f t = ∫ s in Ioc 0 t, R (t - s) (f s) := by
  change (if 0 ≤ t then ∫ s in Ioc 0 t, R (t - s) (f s) else 0) = _
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]

/-- Evaluation formula for `opVolterraConvOp` at `t < 0`. -/
@[simp]
theorem opVolterraConvOp_apply_neg {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    (R : ℝ → (E →L[𝕜] E)) (f : ℝ → E) {t : ℝ} (ht : t < 0) :
    opVolterraConvOp R f t = 0 := by
  change (if 0 ≤ t then ∫ s in Ioc 0 t, R (t - s) (f s) else 0) = 0
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht))]

end VolterraDefs

/-- Every `Φ ∈ L¹([0, ∞); ℝ)` automatically satisfies the tail and sliding-window decay hypotheses
of Proposition `THF201`. -/
theorem integrableOn_Ici_satisfies_volterra_decay {Φ : ℝ → ℝ}
    (hΦ : IntegrableOn Φ (Ici (0 : ℝ))) :
    Tendsto (fun t : ℝ ↦ ∫ s in Ioi t, ‖Φ s‖) atTop (𝓝 0) ∧
      ∀ r : ℝ, 0 < r → Tendsto (fun t : ℝ ↦ ∫ s in Ioc 0 r, ‖Φ (t - s)‖) atTop (𝓝 0) := by
  have hΦ_ind : Integrable (fun s : ℝ ↦ ‖((Ici (0 : ℝ)).indicator Φ) s‖) (volume : Measure ℝ) :=
    (hΦ.integrable_indicator measurableSet_Ici).norm
  have htail : Tendsto (fun t : ℝ ↦ ∫ s in Ioi t, ‖Φ s‖) atTop (𝓝 0) := by
    have ht_ind : Tendsto (fun t : ℝ ↦ ∫ s in Ioi t, ‖((Ici (0 : ℝ)).indicator Φ) s‖)
        atTop (𝓝 0) := by
      have h_eq := MeasureTheory.tendsto_setIntegral_of_antitone
        (f := fun s : ℝ ↦ ‖((Ici (0 : ℝ)).indicator Φ) s‖)
        (μ := (volume : Measure ℝ)) (ι := ℝ) (s := fun t : ℝ ↦ Ioi t)
        (fun _ ↦ measurableSet_Ioi) (fun _ _ hab _ hx ↦ lt_of_le_of_lt hab hx)
        ⟨0, hΦ_ind.integrableOn⟩
      have hinter : (⋂ t : ℝ, Ioi t) = ∅ := by
        ext x; simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false, not_forall, not_lt]
        exact ⟨x + 1, by linarith⟩
      simpa [hinter] using h_eq
    refine ht_ind.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
      simp [Set.indicator_of_mem, ht.trans (mem_Ioi.mp hs).le]
  refine ⟨htail, fun r _ ↦ ?_⟩
  have h_bound : ∀ᶠ t : ℝ in atTop,
      ∫ s in Ioc 0 r, ‖Φ (t - s)‖ ≤ ∫ s in Ioi (t - r), ‖Φ s‖ := by
    filter_upwards [eventually_ge_atTop r] with t ht
    have h_eq : (∫ s in Ioc 0 r, ‖Φ (t - s)‖) = ∫ u in Ioo (t - r) t, ‖Φ u‖ := by
      rw [← intervalIntegral.integral_of_le (by linarith : 0 ≤ r),
        intervalIntegral.integral_comp_sub_left (fun u ↦ ‖Φ u‖) t,
        intervalIntegral.integral_of_le (by linarith), sub_zero]
      exact integral_Ioc_eq_integral_Ioo
    rw [h_eq]
    exact setIntegral_mono_set
      (IntegrableOn.mono_set (Integrable.norm hΦ) (Ioi_subset_Ici (sub_nonneg.mpr ht)))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun _ hx ↦ hx.1)
  refine squeeze_zero' ?_ h_bound (htail.comp (tendsto_id.atTop_add tendsto_const_nhds))
  exact Filter.Eventually.of_forall fun _ ↦
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _

private lemma indicator_Ici_opKernel_props {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {R : ℝ → (E →L[𝕜] E)}
    (hR_ae : ∀ x : E, AEStronglyMeasurable (fun t ↦ R t x)
      ((volume : Measure ℝ).restrict (Ici 0)))
    {φ : ℝ → ℝ} (hφ : IntegrableOn φ (Ici (0 : ℝ))) (hR_le : ∀ η ≥ 0, ‖R η‖ ≤ φ η) :
    (∀ x : E, AEStronglyMeasurable (fun η ↦ ((Ici (0 : ℝ)).indicator R) η x)
        (volume : Measure ℝ)) ∧
      Integrable ((Ici (0 : ℝ)).indicator φ) (volume : Measure ℝ) ∧
      ∀ η : ℝ, ‖((Ici (0 : ℝ)).indicator R) η‖ ≤ ((Ici (0 : ℝ)).indicator φ) η :=
  ⟨fun x ↦ by
     have hind : (fun η : ℝ ↦ ((Ici (0 : ℝ)).indicator R) η x) =
         (Ici (0 : ℝ)).indicator (fun η ↦ R η x) := by
       ext η; by_cases hη : η ∈ Ici (0 : ℝ) <;> simp [hη]
     rw [hind]
     exact (aestronglyMeasurable_indicator_iff measurableSet_Ici).mpr (hR_ae x),
   hφ.integrable_indicator measurableSet_Ici,
   fun η ↦ by
     by_cases hη : 0 ≤ η
     · simpa [Set.indicator_of_mem, hη] using hR_le η hη
     · simp [Set.indicator_of_notMem, hη]⟩

private lemma tendsto_Iic_zero_op_integral {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    {R : ℝ → (E →L[𝕜] E)} {φ : ℝ → ℝ} (hφ : IntegrableOn φ (Ici (0 : ℝ)))
    (hR_le : ∀ η ≥ 0, ‖R η‖ ≤ φ η) {g : ℝ → E} {Mg : ℝ} (hg_bdd : ∀ s : ℝ, ‖g s‖ ≤ Mg)
    (htail : Tendsto (fun t : ℝ ↦ ∫ s in Ioi t, ‖φ s‖) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ ∫ s in Iic (0 : ℝ), R (t - s) (g s)) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hnorm : ∀ᶠ t : ℝ in atTop,
      ‖∫ s in Iic (0 : ℝ), R (t - s) (g s)‖ ≤ max Mg 0 * ∫ u in Ioi t, ‖φ u‖ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hmeas_em := (Homeomorph.subLeft t).measurableEmbedding
    have hmp := Measure.measurePreserving_sub_left volume t
    have hpre : (fun s : ℝ ↦ t - s) ⁻¹' Ici t = Iic 0 := by
      ext s; simp only [mem_preimage, mem_Ici, mem_Iic]; constructor <;> intro h <;> linarith
    have h_int_s : IntegrableOn (fun s : ℝ ↦ ‖φ (t - s)‖) (Iic 0) := by
      rw [← hpre]; exact (hmp.integrableOn_comp_preimage hmeas_em).mpr
        (IntegrableOn.mono_set (Integrable.norm hφ) (Ici_subset_Ici.mpr ht))
    have hle1 : ‖∫ s in Iic (0 : ℝ), R (t - s) (g s)‖ ≤
        ∫ s in Iic (0 : ℝ), ‖φ (t - s)‖ * max Mg 0 := by
      refine norm_integral_le_of_norm_le (h_int_s.mul_const _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
      have hts : 0 ≤ t - s := by linarith [mem_Iic.mp hs]
      have hφ0 : 0 ≤ φ (t - s) := (norm_nonneg _).trans (hR_le _ hts)
      calc ‖R (t - s) (g s)‖ ≤ ‖R (t - s)‖ * ‖g s‖ := (R (t - s)).le_opNorm (g s)
        _ ≤ φ (t - s) * max Mg 0 :=
            mul_le_mul (hR_le _ hts) ((hg_bdd s).trans (le_max_left Mg 0)) (norm_nonneg _) hφ0
        _ = ‖φ (t - s)‖ * max Mg 0 := by rw [Real.norm_of_nonneg hφ0]
    refine hle1.trans_eq ?_
    rw [integral_mul_const, mul_comm, ← hpre,
      hmp.setIntegral_preimage_emb hmeas_em (fun u ↦ ‖φ u‖) (Ici t), integral_Ici_eq_integral_Ioi]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm ?_
  simpa using tendsto_const_nhds.mul htail

private lemma countable_not_continuousAt_indicator_Iic_zero {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} (hg : IsPiecewiseContinuousZ g) :
    {t : ℝ | ¬ ContinuousAt ((Iic (0 : ℝ)).indicator g) t}.Countable := by
  refine (Set.countable_range ((↑) : ℤ → ℝ)).mono fun t ht ↦ ?_
  by_contra hnot
  have ht0 : t ≠ 0 := fun h ↦ hnot ⟨0, by simp [h]⟩
  have hcont_g : ContinuousAt g t := by
    by_contra hnc; exact hnot (not_continuousAt_subset_int_of_isPiecewiseContinuousZ hg hnc)
  rcases lt_or_gt_of_ne ht0 with hlt | hgt
  · refine ht (ContinuousAt.congr hcont_g ?_)
    filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
    simp [Set.indicator_of_mem, (mem_Iio.mp hs).le]
  · refine ht (ContinuousAt.congr (f := fun _ ↦ (0 : E)) continuousAt_const ?_)
    filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs
    simp [Set.indicator_of_notMem, not_le.mpr (mem_Ioi.mp hs)]

private lemma continuousOn_Iic_zero_op_integral {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    {R : ℝ → (E →L[𝕜] E)}
    (hR_ae : ∀ x : E, AEStronglyMeasurable (fun t ↦ R t x)
      ((volume : Measure ℝ).restrict (Ici 0)))
    {φ : ℝ → ℝ} (hφ : IntegrableOn φ (Ici (0 : ℝ))) (hR_le : ∀ η ≥ 0, ‖R η‖ ≤ φ η)
    {g : ℝ → E} (hg : IsBoundedZAlmostAutomorphic g) :
    ContinuousOn (fun t : ℝ ↦ ∫ s in Iic (0 : ℝ), R (t - s) (g s)) (Ici (0 : ℝ)) := by
  obtain ⟨Mg, hMg⟩ := isBounded_iff_forall_norm_le.mp hg.isBounded_range
  obtain ⟨hR_ind_ae, hφ_ind, hR_ind_le⟩ := indicator_Ici_opKernel_props hR_ae hφ hR_le
  let R_ind := (Ici (0 : ℝ)).indicator R
  let g_ind := (Iic (0 : ℝ)).indicator g
  have h_eq : EqOn (fun t : ℝ ↦ ∫ s in Iic (0 : ℝ), R (t - s) (g s))
      (fun t : ℝ ↦ ∫ η : ℝ, R_ind η (g_ind (t - η))) (Ici (0 : ℝ)) := by
    intro t ht
    have h0 := integral_sub_left_eq_self
      (fun s : ℝ ↦ R_ind (t - s) (g_ind s)) (volume : Measure ℝ) t
    change (∫ s in Iic (0 : ℝ), R (t - s) (g s)) = ∫ η : ℝ, R_ind η (g_ind (t - η))
    rw [show (∫ η : ℝ, R_ind η (g_ind (t - η))) = ∫ s : ℝ, R_ind (t - s) (g_ind s) by
      simpa only [sub_sub_cancel] using h0, ← integral_indicator measurableSet_Iic]
    congr 1; ext s
    by_cases hs : s ≤ 0
    · simp [R_ind, g_ind, Set.indicator_of_mem, hs, (by linarith [mem_Ici.mp ht] : 0 ≤ t - s)]
    · simp [R_ind, g_ind, Set.indicator_of_notMem, hs]
  refine ContinuousOn.congr (Continuous.continuousOn ?_) h_eq
  refine continuous_opConv_kernel hR_ind_ae hφ_ind hR_ind_le
    (countable_not_continuousAt_indicator_Iic_zero hg.isZAlmostAutomorphic.isPiecewiseContinuousZ)
    (M := max Mg 0) fun s ↦ ?_
  by_cases hmem : s ≤ 0
  · simpa [g_ind, Set.indicator_of_mem, hmem] using (hMg _ ⟨s, rfl⟩).trans (le_max_left Mg 0)
  · rw [show g_ind s = 0 by simp [g_ind, Set.indicator_of_notMem, hmem], norm_zero]
    exact le_max_right Mg 0

private lemma continuousOn_opVolterra_vanishing {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    {R : ℝ → (E →L[𝕜] E)}
    (hR_ae : ∀ x : E, AEStronglyMeasurable (fun t ↦ R t x)
      ((volume : Measure ℝ).restrict (Ici 0)))
    {φ : ℝ → ℝ} (hφ : IntegrableOn φ (Ici (0 : ℝ))) (hR_le : ∀ η ≥ 0, ‖R η‖ ≤ φ η)
    {h : ℝ → E} (hh : IsVanishingPCZ h) :
    ContinuousOn (fun t : ℝ ↦ opVolterraConvOp R h t) (Ici (0 : ℝ)) := by
  obtain ⟨Mh, hMh0, hMh⟩ := hh.exists_norm_le_nonneg
  obtain ⟨hR_ind_ae, hφ_ind, hR_ind_le⟩ := indicator_Ici_opKernel_props hR_ae hφ hR_le
  let h_ext := cutNonneg h
  let R_ind := (Ici (0 : ℝ)).indicator R
  have h_eq : EqOn (fun t : ℝ ↦ opVolterraConvOp R h t)
      (fun t : ℝ ↦ ∫ η : ℝ, R_ind η (h_ext (t - η))) (Ici (0 : ℝ)) := by
    intro t ht
    change opVolterraConvOp R h t = ∫ η : ℝ, R_ind η (h_ext (t - η))
    rw [opVolterraConvOp_apply_nonneg R h ht]
    have h0 := integral_sub_left_eq_self
      (fun s : ℝ ↦ R_ind (t - s) (h_ext s)) (volume : Measure ℝ) t
    rw [show (∫ η : ℝ, R_ind η (h_ext (t - η))) = ∫ s : ℝ, R_ind (t - s) (h_ext s) by
      simpa only [sub_sub_cancel] using h0,
      integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae ?_
    have hae0 : ∀ᵐ s : ℝ ∂(volume : Measure ℝ), s ≠ 0 := by rw [MeasureTheory.ae_iff]; simp
    have haet : ∀ᵐ s : ℝ ∂(volume : Measure ℝ), s ≠ t := by rw [MeasureTheory.ae_iff]; simp
    filter_upwards [hae0, haet] with s hs0 hst
    by_cases hs_pos : 0 < s
    · by_cases hs_lt : s < t
      · simp [R_ind, h_ext, cutNonneg, Set.indicator_of_mem,
          (⟨hs_pos, hs_lt⟩ : s ∈ Ioo 0 t), hs_pos.le, (by linarith : 0 ≤ t - s)]
      · have hs_not : s ∉ Ioo 0 t := fun hm ↦ hs_lt hm.2
        have hs_gt : t < s := lt_of_le_of_ne (not_lt.mp hs_lt) hst.symm
        simp [R_ind, Set.indicator_of_notMem, hs_not, (by linarith : ¬(0 ≤ t - s))]
    · have hs_not : s ∉ Ioo 0 t := fun hm ↦ hs_pos hm.1
      have hs_neg : ¬(0 ≤ s) := fun hle ↦ hs0 (le_antisymm (not_lt.mp hs_pos) hle)
      simp [R_ind, h_ext, cutNonneg, Set.indicator_of_notMem, hs_not, hs_neg]
  refine ContinuousOn.congr (Continuous.continuousOn ?_) h_eq
  refine continuous_opConv_kernel hR_ind_ae hφ_ind hR_ind_le
    ((Set.countable_range ((↑) : ℤ → ℝ)).mono
      (not_continuousAt_subset_int_of_isPiecewiseContinuousZ
        (isPiecewiseContinuousZ_cutNonneg hh.isPiecewiseContinuousZNonneg)))
    (M := Mh) fun s ↦ ?_
  by_cases hs : 0 ≤ s
  · simpa [h_ext, cutNonneg, Set.indicator_of_mem, hs] using hMh s hs
  · rw [show h_ext s = 0 by simp [h_ext, cutNonneg, Set.indicator_of_notMem, hs], norm_zero]
    exact hMh0

private lemma integrableOn_opVolterra_piece {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {R : ℝ → (E →L[𝕜] E)}
    (hR_ae : ∀ x : E, AEStronglyMeasurable (fun t ↦ R t x)
      ((volume : Measure ℝ).restrict (Ici 0)))
    {φ : ℝ → ℝ} (hφ : IntegrableOn φ (Ici (0 : ℝ))) (hR_le : ∀ η ≥ 0, ‖R η‖ ≤ φ η)
    (t : ℝ) {u : ℝ → E} {s : Set ℝ} (hs : MeasurableSet s) (hs_le : ∀ x ∈ s, x ≤ t)
    (hu_ae : AEStronglyMeasurable u ((volume : Measure ℝ).restrict s))
    {M : ℝ} (hu_bdd : ∀ x ∈ s, ‖u x‖ ≤ M) :
    IntegrableOn (fun x : ℝ ↦ R (t - x) (u x)) s (volume : Measure ℝ) := by
  obtain ⟨hR_ind_ae, hφ_ind, _⟩ := indicator_Ici_opKernel_props hR_ae hφ hR_le
  let R_ind := (Ici (0 : ℝ)).indicator R
  let φ_ind := (Ici (0 : ℝ)).indicator φ
  have hR_sub_ae : ∀ v : E, AEStronglyMeasurable (fun x : ℝ ↦ R_ind (t - x) v)
      ((volume : Measure ℝ).restrict s) := fun v ↦
    ((hR_ind_ae v).comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving).mono_measure
      Measure.restrict_le_self
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ R (t - x) (u x))
      ((volume : Measure ℝ).restrict s) := by
    refine (aestronglyMeasurable_clm_eval hR_sub_ae hu_ae).congr ?_
    filter_upwards [ae_restrict_mem hs] with x hx
    simp [R_ind, sub_nonneg.mpr (hs_le x hx)]
  refine (((hφ_ind.comp_sub_left t).mul_const M).integrableOn).mono' hmeas ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  have htx : 0 ≤ t - x := sub_nonneg.mpr (hs_le x hx)
  have hφ0 : 0 ≤ φ (t - x) := (norm_nonneg _).trans (hR_le _ htx)
  calc ‖R (t - x) (u x)‖ ≤ ‖R (t - x)‖ * ‖u x‖ := (R (t - x)).le_opNorm (u x)
    _ ≤ φ (t - x) * M := mul_le_mul (hR_le _ htx) (hu_bdd x hx) (norm_nonneg _) hφ0
    _ = φ_ind (t - x) * M := by simp [φ_ind, Set.indicator_of_mem, htx]

private lemma tendsto_opVolterra_vanishing {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    {R : ℝ → (E →L[𝕜] E)}
    (hR_ae : ∀ x : E, AEStronglyMeasurable (fun t ↦ R t x)
      ((volume : Measure ℝ).restrict (Ici 0)))
    {φ : ℝ → ℝ} (hφ : IntegrableOn φ (Ici (0 : ℝ))) (hR_le : ∀ η ≥ 0, ‖R η‖ ≤ φ η)
    (hwin : ∃ r₀ > 0, ∀ r > r₀, Tendsto (fun t : ℝ ↦ ∫ s in Ioc 0 r, ‖φ (t - s)‖) atTop (𝓝 0))
    {h : ℝ → E} (hh : IsVanishingPCZ h) :
    Tendsto (fun t : ℝ ↦ opVolterraConvOp R h t) atTop (𝓝 0) := by
  obtain ⟨Mh, hMh0, hMh⟩ := hh.exists_norm_le_nonneg
  obtain ⟨r₀, hr₀, hr_win⟩ := hwin
  let Cφ : ℝ := ∫ u in Ici (0 : ℝ), ‖φ u‖
  have hCφ0 : 0 ≤ Cφ := setIntegral_nonneg measurableSet_Ici fun _ _ ↦ norm_nonneg _
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ε' : ℝ := ε / (2 * (Cφ + 1))
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hh.tendsto_atTop ε' (by positivity)
  let r : ℝ := max (max r₀ T₁) 0 + 1
  have hr_pos : 0 < r := by linarith [le_max_right (max r₀ T₁) 0]
  have hr_gt : r₀ < r := by linarith [le_trans (le_max_left r₀ T₁) (le_max_left (max r₀ T₁) 0)]
  have hr_T₁ : T₁ ≤ r := by linarith [le_trans (le_max_right r₀ T₁) (le_max_left (max r₀ T₁) 0)]
  obtain ⟨T₂, hT₂⟩ :=
    Metric.tendsto_atTop.mp (hr_win r hr_gt) (ε / (2 * (Mh + 1))) (by positivity)
  refine ⟨max r T₂, fun t ht ↦ ?_⟩
  have hrt : r ≤ t := (le_max_left r T₂).trans ht
  have ht0 : 0 ≤ t := hr_pos.le.trans hrt
  rw [dist_zero_right, opVolterraConvOp_apply_nonneg R h ht0]
  have hh_ae := hh.isPiecewiseContinuousZNonneg.aestronglyMeasurable_Ici
  have hint_0r : IntegrableOn (fun s : ℝ ↦ R (t - s) (h s)) (Ioc 0 r) :=
    integrableOn_opVolterra_piece hR_ae hφ hR_le t measurableSet_Ioc (fun _ hs ↦ hs.2.trans hrt)
      (hh_ae.mono_measure (Measure.restrict_mono (fun _ (hs : _ ∈ Ioc 0 r) ↦ hs.1.le) le_rfl))
      (fun s hs ↦ hMh s hs.1.le)
  have hint_rt : IntegrableOn (fun s : ℝ ↦ R (t - s) (h s)) (Ioc r t) :=
    integrableOn_opVolterra_piece hR_ae hφ hR_le t measurableSet_Ioc (fun _ hs ↦ hs.2)
      (hh_ae.mono_measure
        (Measure.restrict_mono (fun _ (hs : _ ∈ Ioc r t) ↦ hr_pos.le.trans hs.1.le) le_rfl))
      (fun s hs ↦ hMh s (hr_pos.le.trans hs.1.le))
  rw [← Ioc_union_Ioc_eq_Ioc hr_pos.le hrt,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint_0r hint_rt]
  have hmeas_em := (Homeomorph.subLeft t).measurableEmbedding
  have hmp := Measure.measurePreserving_sub_left volume t
  have h_int_φ : IntegrableOn (fun s : ℝ ↦ ‖φ (t - s)‖) (Ioc 0 t) := by
    have hpre : (fun s : ℝ ↦ t - s) ⁻¹' Ico 0 t = Ioc 0 t := by
      ext s; simp only [mem_preimage, mem_Ico, mem_Ioc]
      exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
    rw [← hpre]; exact (hmp.integrableOn_comp_preimage hmeas_em).mpr
      (IntegrableOn.mono_set (Integrable.norm hφ) (fun _ (hx : _ ∈ Ico 0 t) ↦ hx.1))
  have h_piece_le : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ t → ∀ {B : ℝ},
      (∀ s ∈ Ioc a b, ‖h s‖ ≤ B) →
      ‖∫ s in Ioc a b, R (t - s) (h s)‖ ≤ (∫ s in Ioc a b, ‖φ (t - s)‖) * B := by
    intro a b ha hab hbt B hB
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le
      ((h_int_φ.mono_set (Ioc_subset_Ioc ha hbt)).mul_const B) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hts : 0 ≤ t - s := sub_nonneg.mpr (hs.2.trans hbt)
    have hφ0 : 0 ≤ φ (t - s) := (norm_nonneg _).trans (hR_le _ hts)
    calc ‖R (t - s) (h s)‖ ≤ ‖R (t - s)‖ * ‖h s‖ := (R (t - s)).le_opNorm (h s)
      _ ≤ φ (t - s) * B := mul_le_mul (hR_le _ hts) (hB s hs) (norm_nonneg _) hφ0
      _ = ‖φ (t - s)‖ * B := by rw [Real.norm_of_nonneg hφ0]
  have h_part1 : ‖∫ s in Ioc 0 r, R (t - s) (h s)‖ < ε / 2 := by
    have hwin_t : ∫ s in Ioc 0 r, ‖φ (t - s)‖ < ε / (2 * (Mh + 1)) := by
      have hd := hT₂ t ((le_max_right r T₂).trans ht)
      rw [dist_zero_right, Real.norm_of_nonneg
        (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _)] at hd
      exact hd
    calc ‖∫ s in Ioc 0 r, R (t - s) (h s)‖
        ≤ (∫ s in Ioc 0 r, ‖φ (t - s)‖) * Mh :=
          h_piece_le le_rfl hr_pos.le hrt (fun s hs ↦ hMh s hs.1.le)
      _ ≤ (ε / (2 * (Mh + 1))) * Mh := mul_le_mul_of_nonneg_right hwin_t.le hMh0
      _ < ε / 2 := by
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h_part2 : ‖∫ s in Ioc r t, R (t - s) (h s)‖ < ε / 2 := by
    have hsub_le : ∫ s in Ioc r t, ‖φ (t - s)‖ ≤ Cφ := by
      have hpre : (fun s : ℝ ↦ t - s) ⁻¹' Ico 0 (t - r) = Ioc r t := by
        ext s; simp only [mem_preimage, mem_Ico, mem_Ioc]
        exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
      rw [← hpre, hmp.setIntegral_preimage_emb hmeas_em (fun u ↦ ‖φ u‖) (Ico 0 (t - r))]
      exact setIntegral_mono_set (Integrable.norm hφ) (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun _ (hx : _ ∈ Ico 0 (t - r)) ↦ hx.1)
    calc ‖∫ s in Ioc r t, R (t - s) (h s)‖
        ≤ (∫ s in Ioc r t, ‖φ (t - s)‖) * ε' :=
          h_piece_le hr_pos.le hrt le_rfl fun s hs ↦ by
            have hd := hT₁ s (hr_T₁.trans hs.1.le); rw [dist_zero_right] at hd; exact hd.le
      _ ≤ Cφ * ε' := mul_le_mul_of_nonneg_right hsub_le (by positivity)
      _ < ε / 2 := by
        dsimp only [ε']
        rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  exact (norm_add_le _ _).trans_lt (by linarith [h_part1, h_part2])

private theorem isBoundedAsymptoticallyZAA_opVolterra_general {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    {R : ℝ → (E →L[𝕜] E)}
    (hR_meas : ∀ x : E, AEStronglyMeasurable (fun t ↦ R t x)
      ((volume : Measure ℝ).restrict (Ici (0 : ℝ))))
    {φ : ℝ → ℝ} (hφ : IntegrableOn φ (Ici (0 : ℝ))) (hR_le : ∀ η ≥ 0, ‖R η‖ ≤ φ η)
    (htail : Tendsto (fun t : ℝ ↦ ∫ s in Ioi t, ‖φ s‖) atTop (𝓝 0))
    (hwin : ∃ r₀ > 0, ∀ r > r₀, Tendsto (fun t : ℝ ↦ ∫ s in Ioc 0 r, ‖φ (t - s)‖) atTop (𝓝 0))
    {f : ℝ → E} (hf : IsBoundedAsymptoticallyZAlmostAutomorphic f) :
    IsBoundedAsymptoticallyZAlmostAutomorphic (opVolterraConvOp R f) := by
  obtain ⟨g, h, hg, hh, hfg⟩ := isBoundedAsymptoticallyZAlmostAutomorphic_iff.mp hf
  obtain ⟨Mg, hMg⟩ := isBounded_iff_forall_norm_le.mp hg.isBounded_range
  obtain ⟨Mh, _, hMh⟩ := hh.exists_norm_le_nonneg
  obtain ⟨hR_ind_ae, hφ_ind, hR_ind_le⟩ := indicator_Ici_opKernel_props hR_meas hφ hR_le
  let R_ind := (Ici (0 : ℝ)).indicator R
  let g_out : ℝ → E := fun t : ℝ ↦ ∫ η : ℝ, R_ind η (g (t - η))
  let h_out : ℝ → E := fun t : ℝ ↦ opVolterraConvOp R h t - ∫ s in Iic 0, R (t - s) (g s)
  have hh_out_cont : ContinuousOn h_out (Ici (0 : ℝ)) :=
    (continuousOn_opVolterra_vanishing hR_meas hφ hR_le hh).sub
      (continuousOn_Iic_zero_op_integral hR_meas hφ hR_le hg)
  have hh_out_tend : Tendsto h_out atTop (𝓝 0) := by
    simpa [h_out] using
      (tendsto_opVolterra_vanishing hR_meas hφ hR_le hwin hh).sub
        (tendsto_Iic_zero_op_integral hφ hR_le (fun s ↦ hMg _ ⟨s, rfl⟩) htail)
  refine isBoundedAsymptoticallyZAlmostAutomorphic_iff.mpr
    ⟨g_out, h_out, isBoundedZAA_opConv_kernel hR_ind_ae hφ_ind hR_ind_le hg,
     isVanishingPCZ_iff.mpr ⟨isPiecewiseContinuousZNonneg_of_continuousOn hh_out_cont, hh_out_tend⟩,
     ?_⟩
  intro t ht
  have hg_int_Iic : IntegrableOn (fun s : ℝ ↦ R (t - s) (g s)) (Iic t) :=
    integrableOn_opVolterra_piece hR_meas hφ hR_le t measurableSet_Iic
      (fun _ hs ↦ hs) hg.aestronglyMeasurable.restrict
      (fun s _ ↦ (hMg _ ⟨s, rfl⟩).trans (le_max_left Mg 0))
  have hh_ae : AEStronglyMeasurable h ((volume : Measure ℝ).restrict (Ioc 0 t)) :=
    hh.isPiecewiseContinuousZNonneg.aestronglyMeasurable_Ici.mono_measure
      (Measure.restrict_mono (fun _ hs ↦ (mem_Ioc.mp hs).1.le) le_rfl)
  have hh_int_Ioc : IntegrableOn (fun s : ℝ ↦ R (t - s) (h s)) (Ioc 0 t) :=
    integrableOn_opVolterra_piece hR_meas hφ hR_le t measurableSet_Ioc
      (fun _ hs ↦ hs.2) hh_ae (fun s hs ↦ hMh s hs.1.le)
  have hf_eq : opVolterraConvOp R f t =
      (∫ s in Ioc 0 t, R (t - s) (g s)) + ∫ s in Ioc 0 t, R (t - s) (h s) := by
    rw [opVolterraConvOp_apply_nonneg R f ht,
      ← integral_add (hg_int_Iic.mono_set Ioc_subset_Iic_self) hh_int_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [hfg s hs.1.le, map_add]
  have h_split : g_out t =
      (∫ s in Iic 0, R (t - s) (g s)) + ∫ s in Ioc 0 t, R (t - s) (g s) := by
    have h0 := integral_sub_left_eq_self (fun s : ℝ ↦ R_ind (t - s) (g s))
      (volume : Measure ℝ) t
    have h_iic_t : g_out t = ∫ s in Iic t, R (t - s) (g s) := by
      have h_g0 : g_out t = ∫ s : ℝ, R_ind (t - s) (g s) := by
        simpa only [g_out, sub_sub_cancel] using h0
      rw [h_g0, ← integral_indicator measurableSet_Iic]
      congr 1; ext s
      by_cases hs : s ≤ t
      · simp [R_ind, Set.indicator_of_mem, hs, sub_nonneg.mpr hs]
      · simp [R_ind, Set.indicator_of_notMem, hs, (by linarith : ¬(0 ≤ t - s))]
    rw [h_iic_t, ← Iic_union_Ioc_eq_Iic ht]
    exact setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      (hg_int_Iic.mono_set (Iic_subset_Iic.mpr ht)) (hg_int_Iic.mono_set Ioc_subset_Iic_self)
  rw [hf_eq, eq_sub_of_add_eq' h_split.symm]
  dsimp only [h_out]
  rw [opVolterraConvOp_apply_nonneg R h ht]
  abel

/-- **Proposition `THF201`**: for `Φ ∈ L¹([0, ∞); ℝ)` satisfying the tail and sliding-window
decay conditions, the Volterra convolution operator `volterraConvOp Φ` leaves invariant the space
of bounded asymptotically `ℤ`-almost automorphic functions `ℤAAA(ℝ⁺; E)`. -/
theorem isBoundedAsymptoticallyZAlmostAutomorphic_volterraConv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : ℝ → ℝ}
    (hΦ : IntegrableOn Φ (Ici (0 : ℝ)))
    (htail : Tendsto (fun t : ℝ ↦ ∫ s in Ioi t, ‖Φ s‖) atTop (𝓝 0))
    (hwin : ∃ r₀ > 0, ∀ r > r₀, Tendsto (fun t : ℝ ↦ ∫ s in Ioc 0 r, ‖Φ (t - s)‖) atTop (𝓝 0))
    {f : ℝ → E} (hf : IsBoundedAsymptoticallyZAlmostAutomorphic f) :
    IsBoundedAsymptoticallyZAlmostAutomorphic (volterraConvOp Φ f) := by
  have h_eq : volterraConvOp Φ f = opVolterraConvOp (scalarToOpKernel (E := E) Φ) f := by
    ext t
    by_cases ht : 0 ≤ t
    · rw [volterraConvOp_apply_nonneg Φ f ht, opVolterraConvOp_apply_nonneg _ f ht]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      simp [scalarToOpKernel]
    · rw [volterraConvOp_apply_neg Φ f (not_le.mp ht),
        opVolterraConvOp_apply_neg _ f (not_le.mp ht)]
  rw [h_eq]
  have hR_ae : ∀ x : E, AEStronglyMeasurable (fun η ↦ scalarToOpKernel (E := E) Φ η x)
      ((volume : Measure ℝ).restrict (Ici (0 : ℝ))) := fun x ↦ by
    refine (aestronglyMeasurable_indicator_iff measurableSet_Ici).mp ?_
    have hind_eq : (Ici (0 : ℝ)).indicator (fun η ↦ scalarToOpKernel (E := E) Φ η x) =
        fun η ↦ scalarToOpKernel (E := E) ((Ici (0 : ℝ)).indicator Φ) η x := by
      ext η; by_cases hη : 0 ≤ η <;> simp [scalarToOpKernel, hη]
    rw [hind_eq]
    exact aestronglyMeasurable_scalarToOpKernel (hΦ.integrable_indicator measurableSet_Ici) x
  refine isBoundedAsymptoticallyZAA_opVolterra_general hR_ae (Integrable.norm hΦ)
    (fun η _ ↦ opNorm_scalarToOpKernel_le Φ η) ?_ ?_ hf
  · refine htail.congr fun t ↦ setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    simp [Real.norm_eq_abs]
  · obtain ⟨r₀, hr₀, hr⟩ := hwin
    refine ⟨r₀, hr₀, fun r hr0 ↦ (hr r hr0).congr fun t ↦ ?_⟩
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    simp [Real.norm_eq_abs]

/-- Unconditional version of Proposition `THF201`: for any `Φ ∈ L¹([0, ∞); ℝ)`, `volterraConvOp Φ`
preserves bounded asymptotic `ℤ`-almost automorphy. -/
theorem isBoundedAsymptoticallyZAlmostAutomorphic_volterraConv_of_integrableOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : ℝ → ℝ}
    (hΦ : IntegrableOn Φ (Ici (0 : ℝ))) {f : ℝ → E}
    (hf : IsBoundedAsymptoticallyZAlmostAutomorphic f) :
    IsBoundedAsymptoticallyZAlmostAutomorphic (volterraConvOp Φ f) :=
  let ⟨htail, hwin⟩ := integrableOn_Ici_satisfies_volterra_decay hΦ
  isBoundedAsymptoticallyZAlmostAutomorphic_volterraConv hΦ htail
    ⟨1, zero_lt_one, fun r hr ↦ hwin r (zero_lt_one.trans hr)⟩ hf

/-- **Corollary (Section 3.4)**: if `(R(t))_{t ≥ 0}` is a strongly measurable family of bounded
linear operators on `E` (i.e. `t ↦ R(t) x` is a.e. strongly measurable on `[0, ∞)` for every
`x : E`) satisfying the exponential bound `‖R(t)‖ ≤ M e^{-ω t}` (`M ≥ 0, ω > 0`), then the
operator-valued Volterra convolution `t ↦ ∫₀ᵗ R(t - s) f(s) ds` leaves invariant the space of
bounded asymptotically `ℤ`-almost automorphic functions `ℤAAA(ℝ⁺; E)`. -/
theorem isBoundedAsymptoticallyZAlmostAutomorphic_opVolterraConv {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    {R : ℝ → (E →L[𝕜] E)}
    (hR_meas : ∀ x : E, AEStronglyMeasurable (fun t ↦ R t x)
      ((volume : Measure ℝ).restrict (Ici (0 : ℝ))))
    (hR_bd : ∃ M ≥ 0, ∃ ω > 0, ∀ t ≥ 0, ‖R t‖ ≤ M * Real.exp (-ω * t))
    {f : ℝ → E} (hf : IsBoundedAsymptoticallyZAlmostAutomorphic f) :
    IsBoundedAsymptoticallyZAlmostAutomorphic (opVolterraConvOp R f) := by
  obtain ⟨M, _, ω, hω, hR_le_exp⟩ := hR_bd
  let φ : ℝ → ℝ := fun t ↦ M * Real.exp (-ω * t)
  have hφ : IntegrableOn φ (Ici (0 : ℝ)) := by
    have h_ioi : IntegrableOn (fun x : ℝ ↦ Real.exp (-ω * x)) (Ioi (0 : ℝ)) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hω) 0
    exact (h_ioi.congr_set_ae Ioi_ae_eq_Ici.symm).const_mul M
  obtain ⟨htail, hwin⟩ := integrableOn_Ici_satisfies_volterra_decay hφ
  exact isBoundedAsymptoticallyZAA_opVolterra_general hR_meas hφ
    (fun η hη ↦ hR_le_exp η hη) htail
    ⟨1, zero_lt_one, fun r hr ↦ hwin r (zero_lt_one.trans hr)⟩ hf

end VolterraZAAA

/-! ### Section 4.4: Continuous $\mathbb{Z}$-Almost Automorphic Solution of 1D Heat Equation -/

section HeatEquation1D

/-- For `t > 0`, the time slice `TauCeti.heatCauchyPotential u₀ t` of the 1D Cauchy heat
potential equals `convOp (TauCeti.heatKernel t) u₀`. -/
theorem heatCauchyPotential_slice_eq_convOp (u₀ : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    TauCeti.heatCauchyPotential u₀ t = convOp (TauCeti.heatKernel t) u₀ := by
  rw [TauCeti.heatCauchyPotential_eq_convolution_fun u₀ ht]
  ext x
  rw [MeasureTheory.convolution_def, convOp_eq_integral_sub]
  simp only [ContinuousLinearMap.lsmul_apply]

/-- For any bounded `ℤ`-almost automorphic initial datum `u₀ : ℝ → ℝ` (even discontinuous) and
every `t > 0`, the time slice `TauCeti.heatCauchyPotential u₀ t` is bounded `ℤ`-almost automorphic,
uniformly continuous, and hence compact almost automorphic. -/
theorem heatCauchyPotential_slice_isCompactAlmostAutomorphic {u₀ : ℝ → ℝ}
    (hu₀ : IsBoundedZAlmostAutomorphic u₀) {t : ℝ} (ht : 0 < t) :
    IsBoundedZAlmostAutomorphic (TauCeti.heatCauchyPotential u₀ t) ∧
      UniformContinuous (TauCeti.heatCauchyPotential u₀ t) ∧
      IsCompactAlmostAutomorphic (TauCeti.heatCauchyPotential u₀ t) := by
  have hzaa : IsBoundedZAlmostAutomorphic (TauCeti.heatCauchyPotential u₀ t) := by
    rw [heatCauchyPotential_slice_eq_convOp u₀ ht]
    exact isBoundedZAlmostAutomorphic_conv (TauCeti.integrable_heatKernel ht) hu₀
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hu₀.isBounded_range
  let M' := max M 0
  have hM' : ∀ y : ℝ, ‖u₀ y‖ ≤ M' := fun y ↦ (hM _ ⟨y, rfl⟩).trans (le_max_left M 0)
  have hconv_eq := TauCeti.heatCauchyPotential_eq_convolution_fun u₀ ht
  have hcd := TauCeti.contDiff_heatKernel_convolution ht (Filter.Eventually.of_forall hM')
  rw [← hconv_eq] at hcd
  have hdiff : Differentiable ℝ (TauCeti.heatCauchyPotential u₀ t) :=
    hcd.differentiable (by simp)
  let C : NNReal :=
    ⟨max (∫ z : ℝ, ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel t) z‖) 0 * M', by positivity⟩
  have hlip : LipschitzWith C (TauCeti.heatCauchyPotential u₀ t) := by
    refine lipschitzWith_of_nnNorm_fderiv_le hdiff fun x ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, ← norm_iteratedFDeriv_one (𝕜 := ℝ), hconv_eq]
    exact (TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le ht
      (Filter.Eventually.of_forall hM') 1 x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ 0) (le_max_right M 0))
  have huc : UniformContinuous (TauCeti.heatCauchyPotential u₀ t) := hlip.uniformContinuous
  have hkaa : IsCompactAlmostAutomorphic (TauCeti.heatCauchyPotential u₀ t) :=
    isCompactAlmostAutomorphic_iff_isZAlmostAutomorphic_and_uniformContinuous.mpr
      ⟨hzaa.isZAlmostAutomorphic, huc⟩
  exact ⟨hzaa, huc, hkaa⟩

/-- **Theorem `lastthhh`**: if `u₀ : ℝ → ℝ` is bounded, continuous, and `ℤ`-almost automorphic,
then the Cauchy heat potential `u(t, x) = (K_t * u₀)(x)` solves the 1D heat equation
`∂ₜ u - Δ u = 0` on `(0, ∞) × ℝ`, is jointly continuous on `ℝ × ℝ` with `u(0) = u₀`, and satisfies
`u(t, ·) ∈ ℤAA(ℝ; ℝ) ∩ C(ℝ; ℝ)` (and `KAA(ℝ; ℝ)`) for every `t > 0`. -/
theorem heatCauchyPotential_isBoundedZAA_solution {u₀ : ℝ → ℝ}
    (hu₀ : IsBoundedZAlmostAutomorphic u₀) (hu₀_cont : Continuous u₀) :
    InformationTheory.IsHeatEquationSolution (TauCeti.heatCauchyPotential u₀) ∧
      Continuous (fun z : ℝ × ℝ ↦ TauCeti.heatCauchyPotential u₀ z.1 z.2) ∧
      TauCeti.heatCauchyPotential u₀ 0 = u₀ ∧
      ∀ t > 0, IsBoundedZAlmostAutomorphic (TauCeti.heatCauchyPotential u₀ t) ∧
        Continuous (TauCeti.heatCauchyPotential u₀ t) ∧
        IsCompactAlmostAutomorphic (TauCeti.heatCauchyPotential u₀ t) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hu₀.isBounded_range
  refine ⟨?_, TauCeti.continuous_heatCauchyPotential hu₀_cont (fun y ↦ hM _ ⟨y, rfl⟩),
    TauCeti.heatCauchyPotential_zero u₀, fun t ht ↦ ?_⟩
  · rw [InformationTheory.isHeatEquationSolution_iff]
    intro t ht x
    exact TauCeti.hasDerivAt_heatCauchyPotential_of_ae_norm_le
      (Filter.Eventually.of_forall fun y ↦ hM _ ⟨y, rfl⟩) ht x
  · obtain ⟨hzaa, huc, hkaa⟩ := heatCauchyPotential_slice_isCompactAlmostAutomorphic hu₀ ht
    exact ⟨hzaa, huc.continuous, hkaa⟩

/-- **Theorem `lastthhh` (compact almost automorphic initial datum)**: if `u₀ : ℝ → ℝ` is compact
almost automorphic, then `TauCeti.heatCauchyPotential u₀` solves the 1D heat equation with every
positive time slice in `ℤAA(ℝ; ℝ) ∩ C(ℝ; ℝ)` and `KAA(ℝ; ℝ)`. -/
theorem heatCauchyPotential_isCompactAA_solution {u₀ : ℝ → ℝ}
    (hu₀ : IsCompactAlmostAutomorphic u₀) :
    InformationTheory.IsHeatEquationSolution (TauCeti.heatCauchyPotential u₀) ∧
      Continuous (fun z : ℝ × ℝ ↦ TauCeti.heatCauchyPotential u₀ z.1 z.2) ∧
      TauCeti.heatCauchyPotential u₀ 0 = u₀ ∧
      ∀ t > 0, IsBoundedZAlmostAutomorphic (TauCeti.heatCauchyPotential u₀ t) ∧
        Continuous (TauCeti.heatCauchyPotential u₀ t) ∧
        IsCompactAlmostAutomorphic (TauCeti.heatCauchyPotential u₀ t) :=
  heatCauchyPotential_isBoundedZAA_solution
    (isBoundedZAlmostAutomorphic_of_isCompactAlmostAutomorphic hu₀)
    hu₀.uniformContinuous.continuous

end HeatEquation1D

end Papers.arxiv_2406_08088
