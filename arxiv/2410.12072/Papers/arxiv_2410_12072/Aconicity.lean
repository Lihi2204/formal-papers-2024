module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Tanganelli Castrillón, "An improved
   stability result for Grünbaum's inequality", arXiv:2410.12072,
   https://arxiv.org/abs/2410.12072, DOI: https://doi.org/10.1007/s12220-025-02079-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12072.Cones

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Aconicity Index and Non-Reversibility of Grünbaum Stability

The aconicity index `aconicity` and the non-reversibility of Grünbaum stability for
Luca Tanganelli Castrillón, *An improved stability result for Grünbaum's inequality*
(`arXiv:2410.12072`):

1. **Aconicity index (`aconicity`)**: `sInf` of `volume.real (K ∆ C) / volume.real K` over
   cones `C`, nonnegativity, upper bounds from cones, vanishing on cones (in particular on
   compact intervals and `1`-dimensional compact convex sets), the upper bound `aconicity K ≤ 1`,
   and unconditional affine-equivalence invariance (`aconicity_image_affineEquiv`).
2. **Non-reversibility (`\ref{not1}`)**: continuity of halfspace mass along nonzero normals,
   intermediate-value attainment of every halfspace volume fraction `α ∈ [q_n, 1 - q_n]` for any
   cone of positive volume in dimension `n ≥ 2`, the strict inequality `grunbaumConst n < 1 / 2`
   for `n ≥ 2`, and the impossibility of any positive lower bound on `aconicity K` in terms of
   the Grünbaum excess.

## Main declarations (inside `Papers.arxiv_2410_12072`)

- **Aconicity**: `aconicity`, `aconicity_def`, `aconicity_nonneg`,
  `aconicity_le_div_of_isCone`, `aconicity_eq_zero_of_isCone`,
  `aconicity_le_one`, `aconicity_image_affineEquiv`, `aconicity_vadd`,
  `aconicity_neg`, `aconicity_smul`, `aconicity_Icc`,
  `exists_isCone_volume_real_pos`, `aconicity_eq_zero_of_finrank_eq_one`,
  `aconicity_eq_zero_of_isCompact_convex_real`.
- **Non-reversibility**: `continuousAt_volume_real_inter_halfspace`,
  `exists_halfspace_volume_div_eq_of_isCone`,
  `exists_isCone_aconicity_zero_halfspace_eq`, `grunbaumConst_lt_half`,
  `not_exists_pos_lower_bound_aconicity`.

## Source correspondence

`main.tex`:
- Aconicity index $A(K)$ (line 119): `aconicity`.
- Dimension-one vanishing $A(K) = 0$ (line 134): `aconicity_eq_zero_of_finrank_eq_one`,
  `aconicity_eq_zero_of_isCompact_convex_real`.
- Remark `\ref{not1}` (lines 136–138): `exists_halfspace_volume_div_eq_of_isCone`,
  `exists_isCone_aconicity_zero_halfspace_eq`, `not_exists_pos_lower_bound_aconicity`.
- Affine invariance of $A(K)$ (lines 182–184): `aconicity_image_affineEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_12072

open Convex Filter MeasureTheory Set
open scoped Pointwise RealInnerProductSpace Topology symmDiff

private lemma volume_hyperplane_eq_zero_of_norm_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {e : E} (he : ‖e‖ = 1) :
    volume {x : E | ⟪e, x⟫ = 0} = 0 := by
  have hsub : {x : E | ⟪e, x⟫ = 0} = ((ℝ ∙ e)ᗮ : Set E) := by
    ext x
    simp [Submodule.mem_orthogonal_singleton_iff_inner_right]
  have hne_top : (ℝ ∙ e)ᗮ ≠ ⊤ := fun htop ↦ by
    have hmem : e ∈ (ℝ ∙ e)ᗮ := htop ▸ Submodule.mem_top
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_self_eq_norm_sq, he] at hmem
    norm_num at hmem
  rw [hsub]
  exact Measure.addHaar_submodule volume (ℝ ∙ e)ᗮ hne_top

/-! ### 1. Aconicity index (`aconicity`) -/

section Aconicity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **aconicity index** of a set `K ⊆ E`:
`aconicity K = inf { volume.real (K ∆ C) / volume.real K | IsCone C }`. -/
noncomputable def aconicity (K : Set E) : ℝ :=
  sInf ((fun C : Set E ↦ volume.real (K ∆ C) / volume.real K) '' {C : Set E | IsCone C})

/-- Definitional unfolding equality for `aconicity`. -/
theorem aconicity_def (K : Set E) :
    aconicity K =
      sInf ((fun C : Set E ↦ volume.real (K ∆ C) / volume.real K) '' {C : Set E | IsCone C}) :=
  rfl

/-- The aconicity index is always nonnegative. -/
theorem aconicity_nonneg (K : Set E) : 0 ≤ aconicity K := by
  rw [aconicity_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨C, _, rfl⟩
  exact div_nonneg measureReal_nonneg measureReal_nonneg

/-- Every cone `C` gives an upper bound on `aconicity K`. -/
theorem aconicity_le_div_of_isCone {K C : Set E} (hC : IsCone C) :
    aconicity K ≤ volume.real (K ∆ C) / volume.real K := by
  rw [aconicity_def]
  refine csInf_le ⟨0, ?_⟩ ⟨C, hC, rfl⟩
  rintro _ ⟨_, _, rfl⟩
  exact div_nonneg measureReal_nonneg measureReal_nonneg

/-- Every cone has aconicity index `0`. -/
theorem aconicity_eq_zero_of_isCone {C : Set E} (hC : IsCone C) : aconicity C = 0 := by
  refine le_antisymm ?_ (aconicity_nonneg C)
  simpa using aconicity_le_div_of_isCone (K := C) hC

/-- For any set `K` of positive real volume in dimension `≥ 1`, `aconicity K ≤ 1`. -/
theorem aconicity_le_one {K : Set E} (hvol : 0 < volume.real K)
    (hd : 1 ≤ Module.finrank ℝ E) : aconicity K ≤ 1 := by
  have : Nontrivial E := Module.finrank_pos_iff.mp hd
  have hC : IsCone ({(0 : E)} : Set E) := isCone_singleton 0
  have h0 : volume ({(0 : E)} : Set E) = 0 := by
    obtain ⟨u, hu⟩ := exists_ne (0 : E)
    let e := ‖u‖⁻¹ • u
    have he : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
    refine measure_mono_null (fun x hx ↦ ?_) (volume_hyperplane_eq_zero_of_norm_one he)
    rw [mem_singleton_iff.mp hx]
    change ⟪e, 0⟫ = 0
    exact inner_zero_right e
  have hsd_vol : volume (K ∆ ({(0 : E)} : Set E)) = volume K := by
    refine le_antisymm ?_ ?_
    · calc volume (K ∆ ({(0 : E)} : Set E))
          ≤ volume (K ∪ {(0 : E)}) := measure_mono symmDiff_subset_union
        _ ≤ volume K + volume ({(0 : E)} : Set E) := measure_union_le K _
        _ = volume K := by rw [h0, add_zero]
    · calc volume K = volume (K \ {(0 : E)}) := (measure_sdiff_null h0).symm
        _ ≤ volume (K ∆ ({(0 : E)} : Set E)) := measure_mono fun _ hx ↦ Or.inl hx
  have hsd : volume.real (K ∆ ({(0 : E)} : Set E)) = volume.real K := by
    rw [Measure.real, Measure.real, hsd_vol]
  calc aconicity K ≤ volume.real (K ∆ ({(0 : E)} : Set E)) / volume.real K :=
        aconicity_le_div_of_isCone hC
    _ = volume.real K / volume.real K := by rw [hsd]
    _ = 1 := div_self hvol.ne'

/-- Affine equivalences between finite-dimensional real inner product spaces preserve
`aconicity`. -/
theorem aconicity_image_affineEquiv {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (e : E ≃ᵃ[ℝ] F) (K : Set E) :
    aconicity (e '' K) = aconicity K := by
  obtain ⟨c, hc, hvol⟩ := volume_real_image_affineEquiv e
  rw [aconicity_def, aconicity_def]
  congr 1
  ext r
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨C', hC', rfl⟩
    refine ⟨e.symm '' C', (isCone_image_affineEquiv_iff e.symm C').mpr hC', ?_⟩
    have hC'_eq : e '' (e.symm '' C') = C' := by
      rw [← image_comp]
      ext y
      simp
    have hsd : (e '' K) ∆ C' = e '' (K ∆ (e.symm '' C')) := by
      rw [Set.image_symmDiff e.injective, hC'_eq]
    rw [hsd, hvol (K ∆ (e.symm '' C')), hvol K, mul_div_mul_left _ _ hc.ne']
  · rintro ⟨C, hC, rfl⟩
    refine ⟨e '' C, hC.image_affineEquiv e, ?_⟩
    rw [← Set.image_symmDiff e.injective, hvol (K ∆ C), hvol K, mul_div_mul_left _ _ hc.ne']

/-- Translation leaves `aconicity` invariant. -/
theorem aconicity_vadd (a : E) (K : Set E) : aconicity (a +ᵥ K) = aconicity K := by
  simpa [← image_vadd] using aconicity_image_affineEquiv (AffineEquiv.constVAdd ℝ E a) K

/-- Reflection leaves `aconicity` invariant. -/
theorem aconicity_neg (K : Set E) : aconicity (-K) = aconicity K := by
  simpa [← image_neg_eq_neg] using
    aconicity_image_affineEquiv (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E).toLinearEquiv.toAffineEquiv
      K

/-- Nonzero scalar dilation leaves `aconicity` invariant. -/
theorem aconicity_smul {r : ℝ} (hr : r ≠ 0) (K : Set E) : aconicity (r • K) = aconicity K := by
  simpa [← image_smul] using
    aconicity_image_affineEquiv (LinearEquiv.smulOfNeZero ℝ E r hr).toAffineEquiv K

/-- Every nonempty compact interval `[a, b] ⊂ ℝ` has aconicity `0`. -/
theorem aconicity_Icc {a b : ℝ} (hab : a ≤ b) : aconicity (Icc a b) = 0 :=
  aconicity_eq_zero_of_isCone (isCone_Icc hab)

/-- Every finite-dimensional real inner product space of dimension `≥ 1` contains a cone of
strictly positive volume and aconicity `0`. -/
theorem exists_isCone_volume_real_pos (hd : 1 ≤ Module.finrank ℝ E) :
    ∃ C : Set E, IsCone C ∧ 0 < volume.real C ∧ aconicity C = 0 := by
  obtain ⟨C, hC, hC_vol⟩ := exists_isCone_volume_real_pos_body (E := E) hd
  exact ⟨C, hC, hC_vol, aconicity_eq_zero_of_isCone hC⟩

/-- In dimension `1`, every nonempty compact convex set has aconicity `0`. -/
theorem aconicity_eq_zero_of_finrank_eq_one (hd : Module.finrank ℝ E = 1) {K : Set E}
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hK_ne : K.Nonempty) : aconicity K = 0 :=
  aconicity_eq_zero_of_isCone (isCone_of_finrank_eq_one hd hK_conv hK_comp hK_ne)

/-- Every nonempty compact convex subset of `ℝ` has aconicity `0`. -/
theorem aconicity_eq_zero_of_isCompact_convex_real {K : Set ℝ} (hK_conv : Convex ℝ K)
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) : aconicity K = 0 :=
  aconicity_eq_zero_of_isCone (isCone_of_isCompact_convex_real hK_conv hK_comp hK_ne)

end Aconicity

/-! ### 2. Non-reversibility of Grünbaum stability -/

section NonReversibility

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For a compact set `K` and fixed center `b`, the closed halfspace volume
`w ↦ volume.real {x ∈ K | 0 ≤ ⟪w, x - b⟫}` is continuous at every nonzero vector `w₀`. -/
theorem continuousAt_volume_real_inter_halfspace {K : Set E} (hK_comp : IsCompact K)
    (b w₀ : E) (hw₀ : w₀ ≠ 0) :
    ContinuousAt (fun w : E ↦ volume.real {x ∈ K | 0 ≤ ⟪w, x - b⟫}) w₀ := by
  let F : E → E → ℝ := fun w x ↦ ({x ∈ K | 0 ≤ ⟪w, x - b⟫}).indicator (fun _ ↦ 1) x
  let bound : E → ℝ := K.indicator (fun _ ↦ 1)
  have hmeas_set (w : E) : MeasurableSet {x ∈ K | 0 ≤ ⟪w, x - b⟫} :=
    hK_comp.isClosed.measurableSet.inter
      (measurableSet_le measurable_const
        (by fun_prop : Continuous fun x : E ↦ ⟪w, x - b⟫).measurable)
  have hF_eval (w : E) : ∫ x, F w x = volume.real {x ∈ K | 0 ≤ ⟪w, x - b⟫} := by
    rw [integral_indicator (hmeas_set w), setIntegral_const, smul_eq_mul, mul_one]
  have hF_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (F w) volume :=
    Eventually.of_forall fun w ↦ (measurable_const.indicator (hmeas_set w)).aestronglyMeasurable
  have h_bound : ∀ᶠ w in 𝓝 w₀, ∀ᵐ x ∂volume, ‖F w x‖ ≤ bound x :=
    Eventually.of_forall fun w ↦ ae_of_all _ fun x ↦ by
      by_cases hx : x ∈ K
      · by_cases hpos : 0 ≤ ⟪w, x - b⟫
        · simp [F, bound, hx, hpos]
        · simp [F, bound, hx, hpos]
      · simp [F, bound, hx]
  have bound_int : Integrable bound volume :=
    (integrable_indicator_iff hK_comp.isClosed.measurableSet).mpr
      (integrableOn_const (C := 1) hK_comp.measure_lt_top.ne)
  let e₀ : E := ‖w₀‖⁻¹ • w₀
  have he₀ : ‖e₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w₀)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀)]
  have hnull : volume {x : E | ⟪w₀, x - b⟫ = 0} = 0 := by
    have hsub : {x : E | ⟪w₀, x - b⟫ = 0} = b +ᵥ {y : E | ⟪e₀, y⟫ = 0} := by
      ext x
      simp only [mem_ofPred_eq, mem_vadd_set, vadd_eq_add, e₀, inner_smul_left, conj_trivial]
      constructor
      · intro h
        refine ⟨x - b, ?_, by abel⟩
        simp [h]
      · rintro ⟨y, hy, rfl⟩
        have hy' : ⟪w₀, y⟫ = 0 := by
          rcases mul_eq_zero.mp hy with hinv | hy0
          · exact absurd hinv (inv_ne_zero (norm_ne_zero_iff.mpr hw₀))
          · exact hy0
        simpa [add_sub_cancel_left] using hy'
    rw [hsub, measure_vadd]
    exact volume_hyperplane_eq_zero_of_norm_one he₀
  have h_lim : ∀ᵐ x ∂volume, Tendsto (fun w ↦ F w x) (𝓝 w₀) (𝓝 (F w₀ x)) := by
    have hae : ∀ᵐ x ∂volume, ⟪w₀, x - b⟫ ≠ 0 := ae_iff.mpr (by simpa using hnull)
    filter_upwards [hae] with x hx_ne
    have hcont_in : Continuous (fun w : E ↦ ⟪w, x - b⟫) :=
      continuous_id.inner continuous_const
    rcases lt_or_gt_of_ne hx_ne with hlt | hgt
    · have hev : ∀ᶠ w in 𝓝 w₀, ⟪w, x - b⟫ < 0 :=
        hcont_in.continuousAt.tendsto.eventually (Iio_mem_nhds hlt)
      refine tendsto_const_nhds.congr' (hev.mono fun w hw ↦ ?_)
      simp [F, not_le.mpr hw, not_le.mpr hlt]
    · have hev : ∀ᶠ w in 𝓝 w₀, 0 < ⟪w, x - b⟫ :=
        hcont_in.continuousAt.tendsto.eventually (Ioi_mem_nhds hgt)
      refine tendsto_const_nhds.congr' (hev.mono fun w hw ↦ ?_)
      by_cases hxK : x ∈ K
      · simp [F, hxK, hw.le, hgt.le]
      · simp [F, hxK]
  have htend := tendsto_integral_filter_of_dominated_convergence bound hF_meas h_bound bound_int
    h_lim
  simpa only [ContinuousAt, hF_eval] using htend

/-- In dimension `n ≥ 2`, given any cone `C` of positive volume and any
`α ∈ [grunbaumConst n, 1 - grunbaumConst n]`, there exists a unit vector `w` such that the closed
halfspace `{x | 0 ≤ ⟪w, x - barycenter C⟫}` captures fraction `α` of `C`. -/
theorem exists_halfspace_volume_div_eq_of_isCone (hd : 2 ≤ Module.finrank ℝ E) {C : Set E}
    (hC : IsCone C) (hC_vol : 0 < volume.real C) {α : ℝ}
    (hα : α ∈ Icc (grunbaumConst (Module.finrank ℝ E))
      (1 - grunbaumConst (Module.finrank ℝ E))) :
    ∃ w : E, ‖w‖ = 1 ∧
      volume.real {x ∈ C | 0 ≤ ⟪w, x - barycenter C⟫} / volume.real C = α := by
  obtain ⟨e, he, he_pos, he_neg⟩ := hC.exists_unit_halfspace_eq_grunbaumConst hC_vol
  have hrank : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (by omega : 1 < Module.finrank ℝ E)
  have hpc := isPathConnected_sphere hrank (0 : E) zero_le_one
  have he_sph : e ∈ Metric.sphere (0 : E) 1 := by simpa [Metric.mem_sphere] using he
  have hne_sph : -e ∈ Metric.sphere (0 : E) 1 := by simpa [Metric.mem_sphere] using he
  obtain ⟨γ, hγ⟩ := hpc.joinedIn e he_sph (-e) hne_sph
  let φ : E → ℝ := fun w ↦ volume.real {x ∈ C | 0 ≤ ⟪w, x - barycenter C⟫} / volume.real C
  have hφ_cont : Continuous (fun t : unitInterval ↦ φ (γ t)) := by
    refine Continuous.div_const ?_ _
    rw [continuous_iff_continuousAt]
    intro t
    have hγ_ne : γ t ≠ 0 := fun h0 ↦ by
      have hm := hγ t
      rw [h0, Metric.mem_sphere, dist_zero_left, norm_zero] at hm
      norm_num at hm
    exact (continuousAt_volume_real_inter_halfspace hC.isCompact (barycenter C) (γ t) hγ_ne).comp
      (γ.continuous.continuousAt)
  let ψ : ℝ → ℝ := fun t ↦ φ (γ (Set.projIcc 0 1 zero_le_one t))
  have hψ_cont : ContinuousOn ψ (Icc (0 : ℝ) 1) :=
    (hφ_cont.comp continuous_projIcc).continuousOn
  have hψ0 : ψ 0 = grunbaumConst (Module.finrank ℝ E) := by
    dsimp only [ψ]
    rw [Set.projIcc_left zero_le_one]
    simpa [φ, γ.source] using he_pos
  have hψ1 : ψ 1 = 1 - grunbaumConst (Module.finrank ℝ E) := by
    dsimp only [ψ]
    rw [Set.projIcc_right zero_le_one]
    simpa [φ, γ.target] using he_neg
  have hmem : α ∈ Icc (ψ 0) (ψ 1) := by rwa [hψ0, hψ1]
  obtain ⟨t, ht, hψt⟩ := intermediate_value_Icc zero_le_one hψ_cont hmem
  refine ⟨γ (Set.projIcc 0 1 zero_le_one t), ?_, ?_⟩
  · simpa [Metric.mem_sphere] using hγ (Set.projIcc 0 1 zero_le_one t)
  · exact hψt

/-- In every dimension `n ≥ 2`, there exists a cone `C` with `0 < volume.real C` and
`aconicity C = 0` whose halfspace volume fractions through `barycenter C` attain every value
`α ∈ [grunbaumConst n, 1 - grunbaumConst n]`. -/
theorem exists_isCone_aconicity_zero_halfspace_eq (hd : 2 ≤ Module.finrank ℝ E) :
    ∃ C : Set E, IsCone C ∧ 0 < volume.real C ∧ aconicity C = 0 ∧
      ∀ α ∈ Icc (grunbaumConst (Module.finrank ℝ E))
        (1 - grunbaumConst (Module.finrank ℝ E)),
        ∃ w : E, w ≠ 0 ∧
          volume.real {x ∈ C | 0 ≤ ⟪w, x - barycenter C⟫} / volume.real C = α := by
  obtain ⟨C, hC, hC_vol, hC_ac⟩ := exists_isCone_volume_real_pos (E := E) (by omega)
  refine ⟨C, hC, hC_vol, hC_ac, fun α hα ↦ ?_⟩
  obtain ⟨w, hw_norm, hw_eq⟩ := exists_halfspace_volume_div_eq_of_isCone hd hC hC_vol hα
  exact ⟨w, fun h0 ↦ by simp [h0] at hw_norm, hw_eq⟩

/-- Strict upper bound `grunbaumConst n < 1 / 2` for `n ≥ 2`. -/
theorem grunbaumConst_lt_half {n : ℕ} (hn : 2 ≤ n) : grunbaumConst n < 1 / 2 := by
  rw [grunbaumConst_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hgt : (2 : ℝ) < (1 + 1 / (n : ℝ)) ^ n := by
    rw [add_comm (1 : ℝ) (1 / (n : ℝ)), add_pow]
    have hsub : ({0, 1, 2} : Finset ℕ) ⊆ Finset.range (n + 1) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rw [Finset.mem_range]
      rcases hk with rfl | rfl | rfl <;> omega
    have hle : (∑ k ∈ ({0, 1, 2} : Finset ℕ),
        (1 / (n : ℝ)) ^ k * (1 : ℝ) ^ (n - k) * ↑(n.choose k)) ≤
        ∑ k ∈ Finset.range (n + 1),
          (1 / (n : ℝ)) ^ k * (1 : ℝ) ^ (n - k) * ↑(n.choose k) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ by positivity
    have h012 : (∑ k ∈ ({0, 1, 2} : Finset ℕ),
        (1 / (n : ℝ)) ^ k * (1 : ℝ) ^ (n - k) * ↑(n.choose k)) =
        2 + (1 / (n : ℝ)) ^ 2 * ↑(n.choose 2) := by
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, pow_one,
        Nat.choose_one_right, one_div]
      have hinv : (n : ℝ)⁻¹ * (n : ℝ) = 1 := inv_mul_cancel₀ hn_pos.ne'
      linarith
    have hpos2 : 0 < (1 / (n : ℝ)) ^ 2 * ↑(n.choose 2) := by
      have hc2 : (0 : ℝ) < n.choose 2 := Nat.cast_pos.mpr (Nat.choose_pos hn)
      positivity
    linarith
  have hrew : ((n : ℝ) / ((n : ℝ) + 1)) ^ n = ((1 + 1 / (n : ℝ)) ^ n)⁻¹ := by
    calc ((n : ℝ) / ((n : ℝ) + 1)) ^ n
        = (((n : ℝ) + 1) / (n : ℝ))⁻¹ ^ n := by rw [inv_div]
      _ = (1 + 1 / (n : ℝ))⁻¹ ^ n := by rw [add_div, div_self hn_pos.ne']
      _ = ((1 + 1 / (n : ℝ)) ^ n)⁻¹ := inv_pow _ _
  rw [hrew]
  simpa [one_div] using inv_strictAnti₀ (by norm_num) hgt

/-- No positive lower bound on `aconicity K` can hold in terms of the Grünbaum excess
`volume.real {x ∈ K | 0 ≤ ⟪w, x - barycenter K⟫} / volume.real K - grunbaumConst n` in
dimension `n ≥ 2`. -/
theorem not_exists_pos_lower_bound_aconicity (hd : 2 ≤ Module.finrank ℝ E) :
    ¬ ∃ φ : ℝ → ℝ, (∀ x : ℝ, 0 < x → 0 < φ x) ∧
      ∀ (K : Set E), Convex ℝ K → IsCompact K → 0 < volume.real K → ∀ w : E, w ≠ 0 →
        φ (volume.real {x ∈ K | 0 ≤ ⟪w, x - barycenter K⟫} / volume.real K -
          grunbaumConst (Module.finrank ℝ E)) ≤ aconicity K := by
  rintro ⟨φ, hφ_pos, hφ_lb⟩
  have hq_lt : grunbaumConst (Module.finrank ℝ E) < 1 / 2 := grunbaumConst_lt_half hd
  let α : ℝ := 1 - grunbaumConst (Module.finrank ℝ E)
  have hα_mem : α ∈ Icc (grunbaumConst (Module.finrank ℝ E))
      (1 - grunbaumConst (Module.finrank ℝ E)) :=
    ⟨by linarith, le_rfl⟩
  obtain ⟨C, hC, hC_vol, hC_ac, hattain⟩ := exists_isCone_aconicity_zero_halfspace_eq hd
  obtain ⟨w, hw_ne, hw_eq⟩ := hattain α hα_mem
  have hdiff_pos : 0 < volume.real {x ∈ C | 0 ≤ ⟪w, x - barycenter C⟫} / volume.real C -
      grunbaumConst (Module.finrank ℝ E) := by
    rw [hw_eq]
    dsimp only [α]
    linarith
  have h1 := hφ_pos _ hdiff_pos
  have h2 := hφ_lb C hC.convex hC.isCompact hC_vol w hw_ne
  linarith

end NonReversibility

end Papers.arxiv_2410_12072
