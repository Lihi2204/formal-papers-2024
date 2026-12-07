module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-François Marckert, Ludovic Morin, "The
   Sylvester question in $\mathbb{R}^d$: convex sets with a flat floor", arXiv:2411.08456 (v2),
   https://arxiv.org/abs/2411.08456. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08456.MultidimQ2SubPrism
public import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Multidimensional Optimization of `Q_K(2)` (Theorems 1.5 and 1.7)

This module completes the formalization of Sections 1 and 2 of Marckert and Morin,
*The Sylvester question in $\mathbb{R}^d$: convex sets with a flat floor* (`arXiv:2411.08456v2`):

- Brunn–Minkowski concavity of `s ↦ (layerVol hd K s) ^ (1 / (d - 1))` on `[0, maxHeight hd K]`
  and exact `layerVol` / `belowVol` formulas for unit mountains (`lemma_zgthehgzfed`).
- Cumulative volume dominance `belowVol hd M t ≤ belowVol hd K t` (`lemma_concl`) and the
  universal lower bound `QFloor hd F M 2 ≤ QFloor hd F K 2` for `K ∈ CCSF hd F`.
- Optimization in `SubPrism(F)` (`theo_prism`, Theorem `theo:Prism`).
- Optimization in `CCSF(F)` (`theo_ccsf`, Theorem `theo:CCSF`), via the wide-trapezoid
  construction `T_h` and strict positivity of expected height.
-/

namespace Papers.arxiv_2411_08456

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators RealInnerProductSpace Pointwise

public section

/-! ### Brunn–Minkowski concavity and Lemma `lem:zgthehgzfed` -/

/-- For `K` with floor `F` (where `F` is a valid floor), every layer at height
`t ∈ [0, maxHeight hd K]` is nonempty. -/
theorem layer_nonempty_of_mem_Icc {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsFloor hd F K)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (maxHeight hd K)) :
    (Layer hd K t).Nonempty := by
  let hd1 : 1 ≤ d := by omega
  obtain ⟨w₀, hw₀⟩ := hF.nonempty
  have hmem0 : embedFloor hd1 w₀ ∈ K := by
    have h := hK.floor_eq.symm ▸ Set.mem_image_of_mem (embedFloor hd1) hw₀
    exact h.1
  obtain ⟨z_max, hz_mem, hz_eq⟩ := exists_mem_lastCoord_eq_maxHeight hF hK
  by_cases hm0 : maxHeight hd K = 0
  · have ht0 : t = 0 := le_antisymm (hm0 ▸ ht.2) ht.1
    refine ⟨w₀, ?_⟩
    rw [mem_layer_iff, ht0, appendCoord_zero]
    exact hmem0
  · have hm_pos : 0 < maxHeight hd K :=
      lt_of_le_of_ne (ht.1.trans ht.2) (Ne.symm hm0)
    set α := t / maxHeight hd K
    have hα0 : 0 ≤ α := div_nonneg ht.1 (le_of_lt hm_pos)
    have hα1 : α ≤ 1 := (div_le_one hm_pos).mpr ht.2
    have hcomb : (1 - α) • embedFloor hd1 w₀ + α • z_max ∈ K :=
      hK.convex (a := 1 - α) (b := α) hmem0 hz_mem (by linarith) hα0 (by ring)
    have hlast : lastCoord hd1 ((1 - α) • embedFloor hd1 w₀ + α • z_max) = t := by
      rw [lastCoord_add, lastCoord_smul, lastCoord_smul, lastCoord_embedFloor, hz_eq, mul_zero,
        zero_add]
      exact div_mul_cancel₀ t (ne_of_gt hm_pos)
    refine ⟨initCoords hd1 ((1 - α) • embedFloor hd1 w₀ + α • z_max), ?_⟩
    rw [mem_layer_iff, ← hlast, appendCoord_init_last]
    exact hcomb

/-- For a convex set `K ⊆ ℝ^d` and `a, b ≥ 0` with `a + b = 1`,
`a • Layer K t₁ + b • Layer K t₂ ⊆ Layer K (a * t₁ + b * t₂)`. -/
private theorem smul_layer_add_smul_layer_subset {d : ℕ} (hd : 2 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Convex ℝ K)
    {t₁ t₂ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • Layer hd K t₁ + b • Layer hd K t₂ ⊆ Layer hd K (a * t₁ + b * t₂) := by
  let hd1 : 1 ≤ d := by omega
  rintro z ⟨_, ⟨z₁, hz₁, rfl⟩, _, ⟨z₂, hz₂, rfl⟩, rfl⟩
  rw [mem_layer_iff] at hz₁ hz₂ ⊢
  have hcomb := hK (a := a) (b := b) hz₁ hz₂ ha hb hab
  have hEq : a • appendCoord hd1 z₁ t₁ + b • appendCoord hd1 z₂ t₂ =
      appendCoord hd1 (a • z₁ + b • z₂) (a * t₁ + b * t₂) := by
    apply (splitLastEquiv hd1).injective
    simp only [map_add, map_smul, splitLastEquiv_apply, initCoords_appendCoord,
      lastCoord_appendCoord, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  exact hEq ▸ hcomb

/-- Brunn–Minkowski concavity (`arkiv_version.tex:581-607`, Lemma `lem:zgthehgzfed`):
for `K ∈ CCSF hd F`, the map `s ↦ (layerVol hd K s) ^ (1 / (d - 1))` is concave on
`[0, maxHeight hd K]`. -/
theorem concaveOn_layerVol_rpow {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : K ∈ CCSF hd F) :
    ConcaveOn ℝ (Set.Icc 0 (maxHeight hd K))
      (fun s => (layerVol hd K s) ^ (1 / ((d : ℝ) - 1))) := by
  have hfloor := ((mem_ccsf_iff hd F K).mp hK).1
  refine ⟨convex_Icc 0 (maxHeight hd K), ?_⟩
  intro t₁ ht₁ t₂ ht₂ a b ha hb hab
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1))) = d - 1 := by simp
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1))) ≠ 0 := by rw [hfinrank]; omega
  have hexp : (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1))) : ℝ)⁻¹ = 1 / ((d : ℝ) - 1) := by
    rw [hfinrank, one_div]
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hA_ne : (Layer hd K t₁).Nonempty := layer_nonempty_of_mem_Icc hF hfloor ht₁
  have hB_ne : (Layer hd K t₂).Nonempty := layer_nonempty_of_mem_Icc hF hfloor ht₂
  have hB_meas : NullMeasurableSet (Layer hd K t₂) volume :=
    (isCompact_layer hd hfloor.isCompact t₂).measurableSet.nullMeasurableSet
  have hsub := smul_layer_add_smul_layer_subset hd hfloor.convex (t₁ := t₁) (t₂ := t₂) ha hb hab
  have hfin_s : volume (Layer hd K (a * t₁ + b * t₂)) ≠ ∞ :=
    (isCompact_layer hd hfloor.isCompact _).measure_lt_top.ne
  have hfin_sum : volume (a • Layer hd K t₁ + b • Layer hd K t₂) ≠ ∞ :=
    ne_top_of_le_ne_top hfin_s (measure_mono hsub)
  have hbm := TauCeti.mul_volume_real_rpow_add_mul_volume_real_rpow_le
    hn hA_ne hB_ne hB_meas ha hb hfin_sum
  rw [hexp] at hbm
  have hmono : volume.real (a • Layer hd K t₁ + b • Layer hd K t₂) ≤
      volume.real (Layer hd K (a * t₁ + b * t₂)) :=
    ENNReal.toReal_mono hfin_s (measure_mono hsub)
  have hrpow_mono :
      (volume.real (a • Layer hd K t₁ + b • Layer hd K t₂)) ^ (1 / ((d : ℝ) - 1)) ≤
      (volume.real (Layer hd K (a * t₁ + b * t₂))) ^ (1 / ((d : ℝ) - 1)) := by
    have hexp_nn : 0 ≤ (1 : ℝ) / ((d : ℝ) - 1) := by
      have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
      positivity
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg hmono hexp_nn
  simpa only [smul_eq_mul, layerVol_def] using hbm.trans hrpow_mono

/-- Explicit weighted inequality of Lemma `lem:zgthehgzfed` (`arkiv_version.tex:583-586`). -/
theorem lemma_zgthehgzfed {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : K ∈ CCSF hd F)
    {t₁ s t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hs₁ : t₁ ≤ s) (hs₂ : s ≤ t₂) (ht₂ : t₂ ≤ maxHeight hd K)
    (hlt : t₁ < t₂) :
    ((t₂ - s) / (t₂ - t₁)) * (layerVol hd K t₁) ^ (1 / ((d : ℝ) - 1)) +
      ((s - t₁) / (t₂ - t₁)) * (layerVol hd K t₂) ^ (1 / ((d : ℝ) - 1)) ≤
      (layerVol hd K s) ^ (1 / ((d : ℝ) - 1)) := by
  have hconc := concaveOn_layerVol_rpow hF hK
  have hpos : 0 < t₂ - t₁ := sub_pos.mpr hlt
  have ha : 0 ≤ (t₂ - s) / (t₂ - t₁) := div_nonneg (sub_nonneg.mpr hs₂) (le_of_lt hpos)
  have hb : 0 ≤ (s - t₁) / (t₂ - t₁) := div_nonneg (sub_nonneg.mpr hs₁) (le_of_lt hpos)
  have hab : (t₂ - s) / (t₂ - t₁) + (s - t₁) / (t₂ - t₁) = 1 := by
    rw [← add_div]
    have hnum : (t₂ - s) + (s - t₁) = t₂ - t₁ := by ring
    rw [hnum, div_self (ne_of_gt hpos)]
  have hcomb : ((t₂ - s) / (t₂ - t₁)) * t₁ + ((s - t₁) / (t₂ - t₁)) * t₂ = s := by
    field_simp [ne_of_gt hpos]; ring
  have h := hconc.2 ⟨ht₁, (hs₁.trans hs₂).trans ht₂⟩ ⟨ht₁.trans (hs₁.trans hs₂), ht₂⟩ ha hb hab
  simpa only [smul_eq_mul, hcomb] using h

/-- Layer volume of a unit mountain on `[0, d]` (`arkiv_version.tex:589`). -/
theorem layerVol_unitMountain {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F)
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsUnitMountain hd F M)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (d : ℝ)) :
    layerVol hd M t = (1 - t / (d : ℝ)) ^ (d - 1) := by
  rcases (isUnitMountain_def hd F M).mp hM with ⟨z, hz, rfl⟩
  have hz_pos : 0 < lastCoord (by omega : 1 ≤ d) z := by rw [hz]; positivity
  rw [layerVol_mountain_eq hF hz_pos t, hz, ite_eq_left ht]

/-- Cumulative volume `belowVol` of a unit mountain on `[0, d]` (`arkiv_version.tex:589`):
`belowVol hd M t = 1 - (1 - t / d)^d`. -/
theorem belowVol_unitMountain {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F)
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsUnitMountain hd F M)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (d : ℝ)) :
    belowVol hd M t = 1 - (1 - t / (d : ℝ)) ^ d := by
  rw [belowVol_def]
  have hcongr : ∫ s in (0 : ℝ)..t, layerVol hd M s =
      ∫ s in (0 : ℝ)..t, (1 - s / (d : ℝ)) ^ (d - 1) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht.1] at hs
    exact layerVol_unitMountain hF hM ⟨hs.1, hs.2.trans ht.2⟩
  rw [hcongr]
  let G : ℝ → ℝ := fun s => -(1 - s / (d : ℝ)) ^ d
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt G ((1 - s / (d : ℝ)) ^ (d - 1)) s := by
    intro s _
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    have h1 : HasDerivAt (fun u => 1 - u / (d : ℝ)) (-(1 / (d : ℝ))) s := by
      have := ((hasDerivAt_id s).div_const (d : ℝ)).const_sub (1 : ℝ)
      simpa using this
    have h2 : HasDerivAt (fun u => -(1 - u / (d : ℝ)) ^ d)
        (-((d : ℝ) * (1 - s / (d : ℝ)) ^ (d - 1) * (-(1 / (d : ℝ))))) s :=
      (h1.pow d).neg
    convert h2 using 1
    field_simp [hd0]
  have hInt : IntervalIntegrable (fun s => (1 - s / (d : ℝ)) ^ (d - 1)) volume 0 t :=
    ((continuous_const.sub (continuous_id.div_const (d : ℝ))).pow (d - 1)).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hInt]
  simp [G]
  ring

/-! ### Lemma `lem:concl` (`belowVol` dominance) and lower bound on `Q_K(2)` -/

/-- Every `K ∈ CCSF hd F` satisfies `maxHeight hd K ≤ d`. -/
theorem maxHeight_le_dim {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : K ∈ CCSF hd F) :
    maxHeight hd K ≤ (d : ℝ) := by
  let hd1 : 1 ≤ d := by omega
  rcases (mem_ccsf_iff hd F K).mp hK with ⟨hfloor, hvol⟩
  obtain ⟨z, hzK, hz_eq⟩ := exists_mem_lastCoord_eq_maxHeight hF hfloor
  have hM_sub : Mountain hd F z ⊆ K := by
    rw [mountain_def]
    refine convexHull_min ?_ hfloor.convex
    rintro x (rfl | ⟨w, hw, rfl⟩)
    · exact hzK
    · exact (hfloor.floor_eq.symm ▸ Set.mem_image_of_mem (embedFloor hd1) hw).1
  have hvol_le : volume.real (Mountain hd F z) ≤ volume.real K :=
    ENNReal.toReal_mono (by rw [hvol]; exact ENNReal.one_ne_top) (measure_mono hM_sub)
  rw [volume_real_mountain hF (hfloor.lastCoord_nonneg hzK), hz_eq, Measure.real, hvol,
    ENNReal.toReal_one] at hvol_le
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  rwa [div_le_one hd_pos] at hvol_le

/-- For `K ∈ CCSF hd F` and `t ≥ maxHeight hd K`, `belowVol hd K t = 1`. -/
private theorem belowVol_eq_one_of_ge_maxHeight {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : K ∈ CCSF hd F)
    {t : ℝ} (ht : maxHeight hd K ≤ t) :
    belowVol hd K t = 1 := by
  have hfloor := ((mem_ccsf_iff hd F K).mp hK).1
  have hm_pos : 0 ≤ maxHeight hd K := le_of_lt (maxHeight_pos_of_mem_ccsf hF hK)
  have hInt := integrable_layerVol hd hfloor.isCompact
  rw [belowVol_def, ← intervalIntegral.integral_add_adjacent_intervals
    hInt.intervalIntegrable hInt.intervalIntegrable (b := maxHeight hd K),
    integral_layerVol_eq_one hF hK]
  have hzero : ∫ s in (maxHeight hd K)..t, layerVol hd K s = 0 := by
    rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
    exact layerVol_eq_zero_of_not_mem_Icc hfloor fun hcc => not_lt.mpr hcc.2 hs.1
  rw [hzero, add_zero]

/-- For `K` with floor `F` and `t ≤ 0`, `belowVol hd K t = 0`. -/
private theorem belowVol_eq_zero_of_nonpos {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsFloor hd F K) {t : ℝ} (ht : t ≤ 0) :
    belowVol hd K t = 0 := by
  rw [belowVol_def, intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht]
  have h0 : ∫ s in Set.Ioc t 0, layerVol hd K s = 0 := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
    exact layerVol_eq_zero_of_not_mem_Icc hK fun hcc => not_lt.mpr hcc.1 hs.2
  rw [h0, neg_zero]

/-- Lemma `lem:concl` (`arkiv_version.tex:576-580, 612-632`):
for every `K ∈ CCSF hd F`, every unit mountain `M`, and every `t : ℝ`,
`belowVol hd M t ≤ belowVol hd K t`. -/
theorem lemma_concl {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : K ∈ CCSF hd F)
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsUnitMountain hd F M)
    (t : ℝ) :
    belowVol hd M t ≤ belowVol hd K t := by
  have hM_ccsf := isUnitMountain_mem_ccsf hF hM
  have hfloorK := ((mem_ccsf_iff hd F K).mp hK).1
  have hfloorM := ((mem_ccsf_iff hd F M).mp hM_ccsf).1
  by_cases ht0 : t ≤ 0
  · rw [belowVol_eq_zero_of_nonpos hfloorK ht0, belowVol_eq_zero_of_nonpos hfloorM ht0]
  push Not at ht0
  have hm_le : maxHeight hd K ≤ (d : ℝ) := maxHeight_le_dim hF hK
  have hm_pos : 0 < maxHeight hd K := maxHeight_pos_of_mem_ccsf hF hK
  have hM_max : maxHeight hd M = (d : ℝ) := by
    rcases (isUnitMountain_def hd F M).mp hM with ⟨z, hz, rfl⟩
    apply le_antisymm
    · rw [maxHeight_def]
      refine csSup_le ?_ ?_
      · obtain ⟨w₀, hw₀⟩ := hF.nonempty
        exact ⟨0, embedFloor (by omega : 1 ≤ d) w₀,
          by rw [mountain_def]; exact subset_convexHull ℝ _ (Or.inr ⟨w₀, hw₀, rfl⟩),
          lastCoord_embedFloor _ w₀⟩
      · rintro _ ⟨x, hx, rfl⟩
        have hmem := lastCoord_mem_Icc_of_mem_mountain hF (by rw [hz]; positivity) hx
        exact hz ▸ hmem.2
    · have hzM : z ∈ Mountain hd F z := by
        rw [mountain_def]; exact subset_convexHull ℝ _ (Or.inl rfl)
      have := lastCoord_le_maxHeight (hd := hd) (isCompact_mountain hF z) hzM
      rwa [hz] at this
  by_cases htd : (d : ℝ) ≤ t
  · rw [belowVol_eq_one_of_ge_maxHeight hF hK (hm_le.trans htd),
      belowVol_eq_one_of_ge_maxHeight hF hM_ccsf (hM_max ▸ htd)]
  push Not at htd
  -- Now `t ∈ (0, d)`. Split on `maxHeight hd K = d` vs `maxHeight hd K < d`.
  rcases eq_or_lt_of_le hm_le with hm_eq | hm_lt
  · -- Case `m_K = d`: K contains a unit mountain `Mountain F z_max`.
    obtain ⟨z, hzK, hz_eq⟩ := exists_mem_lastCoord_eq_maxHeight hF hfloorK
    have hz_d : lastCoord (by omega : 1 ≤ d) z = (d : ℝ) := hz_eq.trans hm_eq
    have hM'_sub : Mountain hd F z ⊆ K := by
      rw [mountain_def]
      refine convexHull_min ?_ hfloorK.convex
      rintro x (rfl | ⟨w, hw, rfl⟩)
      · exact hzK
      · exact (hfloorK.floor_eq.symm ▸ Set.mem_image_of_mem (embedFloor (by omega : 1 ≤ d)) hw).1
    have hM'_unit : IsUnitMountain hd F (Mountain hd F z) :=
      (isUnitMountain_def hd F _).mpr ⟨z, hz_d, rfl⟩
    rw [belowVol_def, belowVol_def]
    refine intervalIntegral.integral_mono_on (le_of_lt ht0)
      (integrable_layerVol hd hfloorM.isCompact).intervalIntegrable
      (integrable_layerVol hd hfloorK.isCompact).intervalIntegrable fun s hs => ?_
    have hs_d : s ∈ Set.Icc (0 : ℝ) (d : ℝ) := ⟨hs.1, hs.2.trans (le_of_lt htd)⟩
    rw [layerVol_unitMountain hF hM hs_d, ← layerVol_unitMountain hF hM'_unit hs_d,
      layerVol_def, layerVol_def]
    refine ENNReal.toReal_mono (isCompact_layer hd hfloorK.isCompact s).measure_lt_top.ne
      (measure_mono fun u hu => ?_)
    rw [mem_layer_iff] at hu ⊢
    exact hM'_sub hu
  · -- Case `m_K < d`: concavity of `Ψ(s) = L_K(s)^(1/(d-1)) - (1 - s/d)` on `[0, m_K]`.
    set m := maxHeight hd K
    have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
      linarith
    have hexp_pos : (0 : ℝ) < 1 / ((d : ℝ) - 1) := by positivity
    let Ψ : ℝ → ℝ := fun s => (layerVol hd K s) ^ (1 / ((d : ℝ) - 1)) - (1 - s / (d : ℝ))
    have hΨ_conc : ConcaveOn ℝ (Set.Icc 0 m) Ψ := by
      refine ⟨convex_Icc 0 m, fun x hx y hy a b ha hb hab => ?_⟩
      have h1 := (concaveOn_layerVol_rpow hF hK).2 hx hy ha hb hab
      simp only [smul_eq_mul, Ψ] at h1 ⊢
      have hlin : a * (1 - x / (d : ℝ)) + b * (1 - y / (d : ℝ)) =
          1 - (a * x + b * y) / (d : ℝ) := by
        have hsum : a + b = 1 := hab
        calc a * (1 - x / (d : ℝ)) + b * (1 - y / (d : ℝ))
            = (a + b) - (a * x + b * y) / (d : ℝ) := by ring
          _ = 1 - (a * x + b * y) / (d : ℝ) := by rw [hsum]
      linarith
    have hΨ0 : Ψ 0 = 0 := by
      simp only [Ψ, zero_div, sub_zero]
      have hL0 : layerVol hd K 0 = 1 := by
        rw [layerVol_def, layer_zero_eq hfloorK, hF.volume_real_eq_one]
      rw [hL0, Real.one_rpow, sub_self]
    have hΨ_sign_iff : ∀ s ∈ Set.Icc (0 : ℝ) (d : ℝ),
        (0 ≤ Ψ s ↔ layerVol hd M s ≤ layerVol hd K s) := by
      intro s hs
      rw [layerVol_unitMountain hF hM hs]
      have h1s : 0 ≤ 1 - s / (d : ℝ) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr hs.2)
      have hrpow_M : ((1 - s / (d : ℝ)) ^ (d - 1)) ^ (1 / ((d : ℝ) - 1)) = 1 - s / (d : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h1s]
        have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        rw [hcast, mul_one_div_cancel (ne_of_gt hd1_pos), Real.rpow_one]
      simp only [Ψ, sub_nonneg]
      constructor
      · intro h
        have hpow := Real.rpow_le_rpow h1s h (le_of_lt hd1_pos)
        rw [← Real.rpow_mul (layerVol_nonneg hd K s), one_div_mul_cancel (ne_of_gt hd1_pos),
          Real.rpow_one] at hpow
        have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        rwa [← hcast, Real.rpow_natCast] at hpow
      · intro h
        have := Real.rpow_le_rpow (pow_nonneg h1s _) h (le_of_lt hexp_pos)
        rwa [hrpow_M] at this
    -- Show there exists `t₀ ∈ (0, m)` with `0 < Ψ t₀`.
    have hex_pos : ∃ t₀ ∈ Set.Ioo 0 m, 0 < Ψ t₀ := by
      by_contra hno
      push Not at hno
      have hle_ae : ∀ s ∈ Set.Ioo 0 m, layerVol hd K s ≤ layerVol hd M s := by
        intro s hs
        have hΨle := hno s hs
        have hsd : s ∈ Set.Icc (0 : ℝ) (d : ℝ) := ⟨le_of_lt hs.1, (le_of_lt hs.2).trans hm_le⟩
        have h1 : (layerVol hd K s) ^ (1 / ((d : ℝ) - 1)) ≤ 1 - s / (d : ℝ) := by
          simpa only [Ψ, sub_nonpos] using hΨle
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (layerVol_nonneg hd K s) _) h1
          (le_of_lt hd1_pos)
        rw [← Real.rpow_mul (layerVol_nonneg hd K s), one_div_mul_cancel (ne_of_gt hd1_pos),
          Real.rpow_one] at hpow
        have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        rw [← hcast, Real.rpow_natCast] at hpow
        rwa [layerVol_unitMountain hF hM hsd]
      have hint_le : ∫ s in (0 : ℝ)..m, layerVol hd K s ≤ ∫ s in (0 : ℝ)..m, layerVol hd M s := by
        rw [intervalIntegral.integral_of_le (le_of_lt hm_pos),
          intervalIntegral.integral_of_le (le_of_lt hm_pos),
          setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
        refine setIntegral_mono_on (integrable_layerVol hd hfloorK.isCompact).integrableOn
          (integrable_layerVol hd hfloorM.isCompact).integrableOn measurableSet_Ioo hle_ae
      rw [integral_layerVol_eq_one hF hK] at hint_le
      have hBM : ∫ s in (0 : ℝ)..m, layerVol hd M s = 1 - (1 - m / (d : ℝ)) ^ d := by
        rw [← belowVol_def]
        exact belowVol_unitMountain hF hM ⟨le_of_lt hm_pos, hm_le⟩
      rw [hBM] at hint_le
      have hpos_pow : 0 < (1 - m / (d : ℝ)) ^ d :=
        pow_pos (sub_pos.mpr ((div_lt_one (by positivity)).mpr hm_lt)) d
      linarith
    obtain ⟨t₀, ht₀, hΨt₀⟩ := hex_pos
    -- Construct the sign-change point `tStar ∈ [0, m]`.
    have hex_star : ∃ tStar ∈ Set.Icc 0 m,
        (∀ s ∈ Set.Ioo 0 tStar, layerVol hd M s ≤ layerVol hd K s) ∧
        (∀ s ∈ Set.Ioo tStar (d : ℝ), layerVol hd K s ≤ layerVol hd M s) := by
      by_cases hΨm : 0 ≤ Ψ m
      · refine ⟨m, ⟨le_of_lt hm_pos, le_rfl⟩, ?_, ?_⟩
        · intro s hs
          have ha : 0 ≤ (m - s) / m := div_nonneg (by linarith [hs.2]) (le_of_lt hm_pos)
          have hb : 0 ≤ s / m := div_nonneg (le_of_lt hs.1) (le_of_lt hm_pos)
          have hab : (m - s) / m + s / m = 1 := by
            rw [← add_div, sub_add_cancel, div_self (ne_of_gt hm_pos)]
          have hcomb : (s / m) * m = s := div_mul_cancel₀ s (ne_of_gt hm_pos)
          have hconc := hΨ_conc.2 ⟨le_rfl, le_of_lt hm_pos⟩ ⟨le_of_lt hm_pos, le_rfl⟩ ha hb hab
          simp only [smul_eq_mul, hΨ0, mul_zero, zero_add, hcomb] at hconc
          have hΨs : 0 ≤ Ψ s := (mul_nonneg hb hΨm).trans hconc
          exact (hΨ_sign_iff s ⟨le_of_lt hs.1, (le_of_lt hs.2).trans hm_le⟩).mp hΨs
        · intro s hs
          have hnot : s ∉ Set.Icc 0 m := fun hcc => not_lt.mpr hcc.2 hs.1
          rw [layerVol_eq_zero_of_not_mem_Icc hfloorK hnot]
          exact layerVol_nonneg hd M s
      · push Not at hΨm
        let S : Set ℝ := {u ∈ Set.Icc 0 m | 0 ≤ Ψ u}
        have hS_ne : S.Nonempty := ⟨t₀, ⟨le_of_lt ht₀.1, le_of_lt ht₀.2⟩, le_of_lt hΨt₀⟩
        have hS_bdd : BddAbove S := ⟨m, fun _ hu => hu.1.2⟩
        set tStar := sSup S
        have htStar_ge : t₀ ≤ tStar :=
          le_csSup hS_bdd ⟨⟨le_of_lt ht₀.1, le_of_lt ht₀.2⟩, le_of_lt hΨt₀⟩
        have htStar_le : tStar ≤ m := csSup_le hS_ne fun _ hu => hu.1.2
        refine ⟨tStar, ⟨(le_of_lt ht₀.1).trans htStar_ge, htStar_le⟩, ?_, ?_⟩
        · intro s hs
          obtain ⟨u, huS, hsu⟩ := exists_lt_of_lt_csSup hS_ne hs.2
          have hu_pos : 0 < u := hs.1.trans hsu
          have ha : 0 ≤ (u - s) / u := div_nonneg (by linarith) (le_of_lt hu_pos)
          have hb : 0 ≤ s / u := div_nonneg (le_of_lt hs.1) (le_of_lt hu_pos)
          have hab : (u - s) / u + s / u = 1 := by
            rw [← add_div, sub_add_cancel, div_self (ne_of_gt hu_pos)]
          have hcomb : (s / u) * u = s := div_mul_cancel₀ s (ne_of_gt hu_pos)
          have hconc := hΨ_conc.2 ⟨le_rfl, le_of_lt hm_pos⟩ huS.1 ha hb hab
          simp only [smul_eq_mul, hΨ0, mul_zero, zero_add, hcomb] at hconc
          have hΨs : 0 ≤ Ψ s := (mul_nonneg hb huS.2).trans hconc
          exact (hΨ_sign_iff s ⟨le_of_lt hs.1, (le_of_lt hs.2).trans (htStar_le.trans hm_le)⟩).mp
            hΨs
        · intro s hs
          by_cases hsm : s ≤ m
          · have hnotS : s ∉ S := fun hmem => not_le.mpr hs.1 (le_csSup hS_bdd hmem)
            have hΨlt : Ψ s < 0 := by
              by_contra hge
              push Not at hge
              exact hnotS ⟨⟨((le_of_lt ht₀.1).trans htStar_ge).trans (le_of_lt hs.1), hsm⟩, hge⟩
            have hsd : s ∈ Set.Icc (0 : ℝ) (d : ℝ) :=
              ⟨((le_of_lt ht₀.1).trans htStar_ge).trans (le_of_lt hs.1), le_of_lt hs.2⟩
            have h1 : (layerVol hd K s) ^ (1 / ((d : ℝ) - 1)) ≤ 1 - s / (d : ℝ) := by
              have := le_of_lt hΨlt; simpa only [Ψ, sub_nonpos] using this
            have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (layerVol_nonneg hd K s) _) h1
              (le_of_lt hd1_pos)
            rw [← Real.rpow_mul (layerVol_nonneg hd K s), one_div_mul_cancel (ne_of_gt hd1_pos),
              Real.rpow_one] at hpow
            have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
            rw [← hcast, Real.rpow_natCast] at hpow
            rwa [layerVol_unitMountain hF hM hsd]
          · have hnot : s ∉ Set.Icc 0 m := fun hcc => hsm hcc.2
            rw [layerVol_eq_zero_of_not_mem_Icc hfloorK hnot]
            exact layerVol_nonneg hd M s
    obtain ⟨tStar, _, hle_left, hle_right⟩ := hex_star
    by_cases ht_le : t ≤ tStar
    · rw [belowVol_def, belowVol_def,
        intervalIntegral.integral_of_le (le_of_lt ht0),
        intervalIntegral.integral_of_le (le_of_lt ht0),
        setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
      refine setIntegral_mono_on (integrable_layerVol hd hfloorM.isCompact).integrableOn
        (integrable_layerVol hd hfloorK.isCompact).integrableOn measurableSet_Ioo fun s hs =>
        hle_left s ⟨hs.1, lt_of_lt_of_le hs.2 ht_le⟩
    · push Not at ht_le
      have hK_d : belowVol hd K (d : ℝ) = 1 := belowVol_eq_one_of_ge_maxHeight hF hK hm_le
      have hM_d : belowVol hd M (d : ℝ) = 1 :=
        belowVol_eq_one_of_ge_maxHeight hF hM_ccsf (le_of_eq hM_max)
      rw [belowVol_def] at hK_d hM_d
      have hK_split : belowVol hd K t + ∫ s in t..(d : ℝ), layerVol hd K s = 1 := by
        rw [belowVol_def, intervalIntegral.integral_add_adjacent_intervals
          (integrable_layerVol hd hfloorK.isCompact).intervalIntegrable
          (integrable_layerVol hd hfloorK.isCompact).intervalIntegrable]
        exact hK_d
      have hM_split : belowVol hd M t + ∫ s in t..(d : ℝ), layerVol hd M s = 1 := by
        rw [belowVol_def, intervalIntegral.integral_add_adjacent_intervals
          (integrable_layerVol hd hfloorM.isCompact).intervalIntegrable
          (integrable_layerVol hd hfloorM.isCompact).intervalIntegrable]
        exact hM_d
      have htail_le :
          ∫ s in t..(d : ℝ), layerVol hd K s ≤ ∫ s in t..(d : ℝ), layerVol hd M s := by
        rw [intervalIntegral.integral_of_le (le_of_lt htd),
          intervalIntegral.integral_of_le (le_of_lt htd),
          setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
        refine setIntegral_mono_on (integrable_layerVol hd hfloorK.isCompact).integrableOn
          (integrable_layerVol hd hfloorM.isCompact).integrableOn measurableSet_Ioo fun s hs =>
          hle_right s ⟨ht_le.trans hs.1, hs.2⟩
      linarith

/-- Fubini identity on `[0, D]`:
`∫ t in 0..D, (∫ s in 0..t, f s) = ∫ s in 0..D, (D - s) * f s`. -/
private theorem integral_belowVol_eq_integral_sub_mul {D : ℝ} (hD : 0 ≤ D)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioc 0 D)) :
    ∫ t in (0 : ℝ)..D, (∫ s in (0 : ℝ)..t, f s) = ∫ s in (0 : ℝ)..D, (D - s) * f s := by
  rw [intervalIntegral.integral_of_le hD, intervalIntegral.integral_of_le hD]
  let g : ℝ × ℝ → ℝ := fun p => if p.2 ≤ p.1 then f p.2 else 0
  have hmeas_le : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
    (isClosed_le continuous_snd continuous_fst).measurableSet
  have hg_int :
      Integrable g ((volume.restrict (Set.Ioc 0 D)).prod (volume.restrict (Set.Ioc 0 D))) := by
    have hbase : Integrable (fun p : ℝ × ℝ => f p.2)
        ((volume.restrict (Set.Ioc 0 D)).prod (volume.restrict (Set.Ioc 0 D))) :=
      hf.comp_snd (μ := volume.restrict (Set.Ioc 0 D))
    have hEq : g = {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p => f p.2) := by
      ext p; simp [g, Set.indicator]
    rw [hEq]
    exact hbase.indicator hmeas_le
  have hlhs : ∫ t in Set.Ioc 0 D, (∫ s in (0 : ℝ)..t, f s) =
      ∫ t in Set.Ioc 0 D, ∫ s in Set.Ioc 0 D, g (t, s) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [intervalIntegral.integral_of_le (le_of_lt ht.1)]
    symm
    calc ∫ s in Set.Ioc 0 D, g (t, s)
        = ∫ s in Set.Ioc 0 D, (Set.Ioc 0 t).indicator f s := by
          refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
          by_cases hst : s ≤ t
          · rw [Set.indicator_of_mem (s := Set.Ioc 0 t) ⟨hs.1, hst⟩]; exact ite_eq_left hst
          · rw [Set.indicator_of_notMem (s := Set.Ioc 0 t) (fun h => hst h.2)]
            exact ite_eq_right hst
      _ = ∫ s in Set.Ioc 0 D ∩ Set.Ioc 0 t, f s := by
          rw [setIntegral_indicator measurableSet_Ioc]
      _ = ∫ s in Set.Ioc 0 t, f s := by
          rw [Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right ht.2)]
  have hrhs : ∫ s in Set.Ioc 0 D, ∫ t in Set.Ioc 0 D, g (t, s) =
      ∫ s in Set.Ioc 0 D, (D - s) * f s := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    calc ∫ t in Set.Ioc 0 D, g (t, s)
        = ∫ t in Set.Ioc 0 D, (Set.Ici s).indicator (fun _ => f s) t := by
          refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
          by_cases hst : s ≤ t
          · rw [Set.indicator_of_mem (s := Set.Ici s) hst]; exact ite_eq_left hst
          · rw [Set.indicator_of_notMem (s := Set.Ici s) hst]; exact ite_eq_right hst
      _ = ∫ t in Set.Ioc 0 D ∩ Set.Ici s, f s := by
          rw [setIntegral_indicator measurableSet_Ici]
      _ = ∫ t in Set.Icc s D, f s := by
          have hEq : Set.Ioc 0 D ∩ Set.Ici s = Set.Icc s D := by
            ext t
            simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
            exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hs.1.trans_le h.1, h.2⟩, h.1⟩⟩
          rw [hEq]
      _ = (D - s) * f s := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hs.2)]
  rw [hlhs, ← integral_prod _ hg_int, integral_prod_symm _ hg_int, hrhs]

/-- Universal lower bound of Theorems `theo:Prism` and `theo:CCSF` (`arkiv_version.tex:398, 413`):
for every `K ∈ CCSF hd F` and every unit mountain `M`, `Q_M(2) ≤ Q_K(2)`. -/
theorem Q_two_unitMountain_le {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : K ∈ CCSF hd F)
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsUnitMountain hd F M) :
    QFloor hd F M 2 ≤ QFloor hd F K 2 := by
  have hM_ccsf := isUnitMountain_mem_ccsf hF hM
  have hfloorK := ((mem_ccsf_iff hd F K).mp hK).1
  have hfloorM := ((mem_ccsf_iff hd F M).mp hM_ccsf).1
  have hD : (0 : ℝ) ≤ (d : ℝ) := by positivity
  have hIntK := integrable_layerVol hd hfloorK.isCompact
  have hIntM := integrable_layerVol hd hfloorM.isCompact
  have hbv_eq : ∀ C : Set (EuclideanSpace ℝ (Fin d)),
      belowVol hd C = fun b => ∫ s in (0 : ℝ)..b, layerVol hd C s := fun C => by
    funext b; exact belowVol_def hd C b
  have hbelow_mono : ∫ t in (0 : ℝ)..(d : ℝ), belowVol hd M t ≤
      ∫ t in (0 : ℝ)..(d : ℝ), belowVol hd K t := by
    have hcontM : IntervalIntegrable (belowVol hd M) volume 0 (d : ℝ) := by
      rw [hbv_eq M]
      exact (intervalIntegral.continuous_primitive
        (fun a b => hIntM.intervalIntegrable) 0).intervalIntegrable 0 (d : ℝ)
    have hcontK : IntervalIntegrable (belowVol hd K) volume 0 (d : ℝ) := by
      rw [hbv_eq K]
      exact (intervalIntegral.continuous_primitive
        (fun a b => hIntK.intervalIntegrable) 0).intervalIntegrable 0 (d : ℝ)
    exact intervalIntegral.integral_mono_on hD hcontM hcontK fun t _ => lemma_concl hF hK hM t
  have hK_fub : ∫ t in (0 : ℝ)..(d : ℝ), belowVol hd K t =
      ∫ s in (0 : ℝ)..(d : ℝ), ((d : ℝ) - s) * layerVol hd K s := by
    rw [hbv_eq K]
    exact integral_belowVol_eq_integral_sub_mul hD hIntK.integrableOn
  have hM_fub : ∫ t in (0 : ℝ)..(d : ℝ), belowVol hd M t =
      ∫ s in (0 : ℝ)..(d : ℝ), ((d : ℝ) - s) * layerVol hd M s := by
    rw [hbv_eq M]
    exact integral_belowVol_eq_integral_sub_mul hD hIntM.integrableOn
  rw [hM_fub, hK_fub] at hbelow_mono
  have hInt_mulK : IntervalIntegrable (fun s => s * layerVol hd K s) volume 0 (d : ℝ) := by
    have hbd : ∀ s ∈ Set.Icc (0 : ℝ) (d : ℝ),
        ‖s * layerVol hd K s‖ ≤ (d : ℝ) * layerVol hd K s := by
      intro s hs
      rw [Real.norm_of_nonneg (mul_nonneg hs.1 (layerVol_nonneg hd K s))]
      exact mul_le_mul_of_nonneg_right hs.2 (layerVol_nonneg hd K s)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hD]
    refine Integrable.mono' (hIntK.integrableOn.const_mul (d : ℝ))
      (continuous_id.aestronglyMeasurable.mul hIntK.1.restrict) ?_
    change ∀ᵐ s ∂volume.restrict (Set.Ioc 0 (d : ℝ)),
      ‖s * layerVol hd K s‖ ≤ (d : ℝ) * layerVol hd K s
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun s hs => hbd s ⟨le_of_lt hs.1, hs.2⟩
  have hInt_mulM : IntervalIntegrable (fun s => s * layerVol hd M s) volume 0 (d : ℝ) := by
    have hbd : ∀ s ∈ Set.Icc (0 : ℝ) (d : ℝ),
        ‖s * layerVol hd M s‖ ≤ (d : ℝ) * layerVol hd M s := by
      intro s hs
      rw [Real.norm_of_nonneg (mul_nonneg hs.1 (layerVol_nonneg hd M s))]
      exact mul_le_mul_of_nonneg_right hs.2 (layerVol_nonneg hd M s)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hD]
    refine Integrable.mono' (hIntM.integrableOn.const_mul (d : ℝ))
      (continuous_id.aestronglyMeasurable.mul hIntM.1.restrict) ?_
    change ∀ᵐ s ∂volume.restrict (Set.Ioc 0 (d : ℝ)),
      ‖s * layerVol hd M s‖ ≤ (d : ℝ) * layerVol hd M s
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun s hs => hbd s ⟨le_of_lt hs.1, hs.2⟩
  have hexpandK : ∫ s in (0 : ℝ)..(d : ℝ), ((d : ℝ) - s) * layerVol hd K s =
      (d : ℝ) - ∫ s in (0 : ℝ)..(d : ℝ), s * layerVol hd K s := by
    have hfun : (fun s => ((d : ℝ) - s) * layerVol hd K s) =
        fun s => (d : ℝ) * layerVol hd K s - s * layerVol hd K s := by funext s; ring
    rw [hfun, intervalIntegral.integral_sub (hIntK.intervalIntegrable.const_mul _) hInt_mulK,
      intervalIntegral.integral_const_mul]
    have h1 : ∫ s in (0 : ℝ)..(d : ℝ), layerVol hd K s = 1 := by
      rw [← belowVol_def]
      exact belowVol_eq_one_of_ge_maxHeight hF hK (maxHeight_le_dim hF hK)
    rw [h1, mul_one]
  have hexpandM : ∫ s in (0 : ℝ)..(d : ℝ), ((d : ℝ) - s) * layerVol hd M s =
      (d : ℝ) - ∫ s in (0 : ℝ)..(d : ℝ), s * layerVol hd M s := by
    have hfun : (fun s => ((d : ℝ) - s) * layerVol hd M s) =
        fun s => (d : ℝ) * layerVol hd M s - s * layerVol hd M s := by funext s; ring
    rw [hfun, intervalIntegral.integral_sub (hIntM.intervalIntegrable.const_mul _) hInt_mulM,
      intervalIntegral.integral_const_mul]
    have h1 : ∫ s in (0 : ℝ)..(d : ℝ), layerVol hd M s = 1 := by
      rw [← belowVol_def]
      exact belowVol_eq_one_of_ge_maxHeight hF hM_ccsf (maxHeight_le_dim hF hM_ccsf)
    rw [h1, mul_one]
  rw [hexpandM, hexpandK] at hbelow_mono
  have hE_le : ∫ s in (0 : ℝ)..(d : ℝ), s * layerVol hd K s ≤
      ∫ s in (0 : ℝ)..(d : ℝ), s * layerVol hd M s := by linarith
  have hQ_d : ∀ {C : Set (EuclideanSpace ℝ (Fin d))}, C ∈ CCSF hd F →
      QFloor hd F C 2 = 1 - (2 / (d : ℝ)) * ∫ s in (0 : ℝ)..(d : ℝ), s * layerVol hd C s := by
    intro C hC
    have hfl := ((mem_ccsf_iff hd F C).mp hC).1
    rw [lemma_eq_QL hF hC]
    have heq : ∫ s in Set.Ioi (0 : ℝ), layerVol hd C s * (s / (d : ℝ)) =
        (1 / (d : ℝ)) * ∫ s in (0 : ℝ)..(d : ℝ), s * layerVol hd C s := by
      rw [intervalIntegral.integral_of_le hD, ← integral_const_mul,
        ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      by_cases hs0 : 0 < s
      · by_cases hsd : s ≤ (d : ℝ)
        · rw [Set.indicator_of_mem (s := Set.Ioi (0 : ℝ)) (Set.mem_Ioi.mpr hs0),
            Set.indicator_of_mem (s := Set.Ioc (0 : ℝ) (d : ℝ)) ⟨hs0, hsd⟩]
          ring
        · have hnot : s ∉ Set.Icc 0 (maxHeight hd C) := fun hcc =>
            hsd (hcc.2.trans (maxHeight_le_dim hF hC))
          rw [Set.indicator_of_mem (s := Set.Ioi (0 : ℝ)) (Set.mem_Ioi.mpr hs0),
            Set.indicator_of_notMem (s := Set.Ioc (0 : ℝ) (d : ℝ)) (fun h => hsd h.2),
            layerVol_eq_zero_of_not_mem_Icc hfl hnot, zero_mul]
      · rw [Set.indicator_of_notMem (s := Set.Ioi (0 : ℝ)) hs0,
          Set.indicator_of_notMem (s := Set.Ioc (0 : ℝ) (d : ℝ)) (fun h => hs0 h.1)]
    rw [heq]
    ring
  rw [hQ_d hM_ccsf, hQ_d hK]
  have h2d : (0 : ℝ) ≤ 2 / (d : ℝ) := by positivity
  nlinarith

/-! ### Theorem `theo:Prism` (`arkiv_version.tex:396-406`) -/

/-- Theorem `theo:Prism` (`arkiv_version.tex:396-406`): optimization of `Q_K(2)` in
`SubPrism(F)`. For every `K ∈ SubPrism(F)` and every unit mountain `M`,
`Q_M(2) ≤ Q_K(2) ≤ Q_{UnitPrism}(2)`, with `Q_M(2) = 1 - 2 / (d + 1)` and
`Q_{UnitPrism}(2) = 1 - 1 / d`. -/
theorem theo_prism {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : K ∈ SubPrism hd F)
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsUnitMountain hd F M) :
    QFloor hd F M 2 ≤ QFloor hd F K 2 ∧
      QFloor hd F K 2 ≤ QFloor hd F (UnitPrism hd F) 2 ∧
      QFloor hd F M 2 = 1 - 2 / ((d : ℝ) + 1) ∧
      QFloor hd F (UnitPrism hd F) 2 = 1 - 1 / (d : ℝ) := by
  refine ⟨Q_two_unitMountain_le hF (subPrism_subset_ccsf hd F hK) hM, ?_,
    Q_two_unitMountain hF hM, Q_two_unitPrism hF⟩
  rw [Q_two_unitPrism hF]
  exact Q_two_subPrism_le hF hK

/-! ### Theorem `theo:CCSF` (`arkiv_version.tex:411-415, 635-644`) -/

/-- Strict upper bound: for every `K ∈ CCSF hd F`, `Q_K(2) < 1`. -/
theorem Q_two_lt_one {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : K ∈ CCSF hd F) :
    QFloor hd F K 2 < 1 := by
  let hd1 : 1 ≤ d := by omega
  rcases (mem_ccsf_iff hd F K).mp hK with ⟨hfloor, hvol⟩
  rw [Q_two_eq_one_sub_two_expect_height hF hK]
  have hpos : 0 < ∫ u in K, lastCoord hd1 u / (d : ℝ) := by
    have hnn : 0 ≤ ∫ u in K, lastCoord hd1 u / (d : ℝ) :=
      setIntegral_nonneg hfloor.isCompact.measurableSet fun u hu =>
        div_nonneg (hfloor.lastCoord_nonneg hu) (by positivity)
    rcases lt_or_eq_of_le hnn with hlt | h0
    · exact hlt
    · exfalso
      have hInt : IntegrableOn (fun u => lastCoord hd1 u / (d : ℝ)) K :=
        ((continuous_lastCoord hd1).div_const (d : ℝ)).continuousOn.integrableOn_compact
          hfloor.isCompact
      have hnn_ae : 0 ≤ᵐ[volume.restrict K] fun u => lastCoord hd1 u / (d : ℝ) := by
        change ∀ᵐ u ∂volume.restrict K, 0 ≤ lastCoord hd1 u / (d : ℝ)
        rw [ae_restrict_iff' hfloor.isCompact.measurableSet]
        exact Filter.Eventually.of_forall fun u hu =>
          div_nonneg (hfloor.lastCoord_nonneg hu) (by positivity)
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn_ae hInt).mp h0.symm
      have hae_last0 : ∀ᵐ u ∂volume.restrict K, lastCoord hd1 u = 0 := by
        filter_upwards [hae0] with u hu
        have hd0 : (d : ℝ) ≠ 0 := by positivity
        exact (div_eq_zero_iff.mp hu).resolve_right hd0
      have hnull1 : volume (K ∩ {u | lastCoord hd1 u ≠ 0}) = 0 := by
        rw [ae_iff] at hae_last0
        have h1 : (volume.restrict K) {u | lastCoord hd1 u ≠ 0} = 0 := hae_last0
        have hmeas_ne : MeasurableSet {u : EuclideanSpace ℝ (Fin d) | lastCoord hd1 u ≠ 0} :=
          (isClosed_eq (continuous_lastCoord hd1) continuous_const).measurableSet.compl
        rw [Measure.restrict_apply hmeas_ne, Set.inter_comm] at h1
        exact h1
      have hcov : K ⊆ (K ∩ {u | lastCoord hd1 u ≠ 0}) ∪ {u | lastCoord hd1 u = 0} := by
        intro u hu
        by_cases h : lastCoord hd1 u = 0
        · exact Or.inr h
        · exact Or.inl ⟨hu, h⟩
      have hvol0 : volume K = 0 := by
        refine le_antisymm ?_ zero_le
        calc volume K
            ≤ volume ((K ∩ {u | lastCoord hd1 u ≠ 0}) ∪ {u | lastCoord hd1 u = 0}) :=
                measure_mono hcov
          _ ≤ volume (K ∩ {u | lastCoord hd1 u ≠ 0}) + volume {u | lastCoord hd1 u = 0} :=
                measure_union_le _ _
          _ = 0 := by rw [hnull1, volume_lastCoord_eq_zero hd, add_zero]
      rw [hvol0] at hvol
      exact zero_ne_one hvol
  linarith

/-- Wide-trapezoid construction (`arkiv_version.tex:637-641`): for every `α > 0`, there exists
`K ∈ CCSF hd F` with `1 - α ≤ Q_K(2)`. -/
theorem exists_ccsf_Q_two_ge {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F)
    {α : ℝ} (hα : 0 < α) :
    ∃ K ∈ CCSF hd F, 1 - α ≤ QFloor hd F K 2 := by
  let hd1 : 1 ≤ d := by omega
  set h := min ((d : ℝ) / 2) ((d : ℝ) * α / 2)
  have hh_pos : 0 < h := lt_min (by positivity) (by positivity)
  have hh_lt_d : h < (d : ℝ) :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith [show (0 : ℝ) < d by positivity])
  have hh_alpha : 2 * h / (d : ℝ) ≤ α := by
    have hle : h ≤ (d : ℝ) * α / 2 := min_le_right _ _
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    rw [div_le_iff₀ hd_pos]
    linarith
  -- Find `c > 0` such that `(h / d) * ∑ j ∈ range d, c ^ j = 1` via IVT.
  let p : ℝ → ℝ := fun c => (h / (d : ℝ)) * ∑ j ∈ Finset.range d, c ^ j
  have hp_cont : ContinuousOn p (Set.Icc 0 ((d : ℝ) / h + 1)) := by
    have hsum_cont : ∀ n : ℕ, Continuous (fun x : ℝ => ∑ j ∈ Finset.range n, x ^ j) := by
      intro n
      induction n with
      | zero => simpa using continuous_const
      | succ k ih =>
        have hEq : (fun x : ℝ => ∑ j ∈ Finset.range (k + 1), x ^ j) =
            fun x => (∑ j ∈ Finset.range k, x ^ j) + x ^ k := by
          funext x; exact Finset.sum_range_succ _ k
        rw [hEq]
        exact ih.add (continuous_pow k)
    exact (continuous_const.mul (hsum_cont d)).continuousOn
  have hp0 : p 0 < 1 := by
    have hsum0 : ∑ j ∈ Finset.range d, (0 : ℝ) ^ j = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; exact zero_pow hj
      · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
    simp only [p, hsum0, mul_one]
    exact (div_lt_one (by positivity)).mpr hh_lt_d
  have hp_hi : 1 < p ((d : ℝ) / h + 1) := by
    have hc_nn : 0 ≤ (d : ℝ) / h + 1 := by positivity
    have h1_mem : 1 ∈ Finset.range d := Finset.mem_range.mpr (by omega)
    have hsum_ge : ((d : ℝ) / h + 1) ^ 1 ≤ ∑ j ∈ Finset.range d, ((d : ℝ) / h + 1) ^ j :=
      Finset.single_le_sum (fun j _ => pow_nonneg hc_nn j) h1_mem
    rw [pow_one] at hsum_ge
    have hmul : (h / (d : ℝ)) * ((d : ℝ) / h + 1) ≤ p ((d : ℝ) / h + 1) :=
      mul_le_mul_of_nonneg_left hsum_ge (by positivity)
    have heval : (h / (d : ℝ)) * ((d : ℝ) / h + 1) = 1 + h / (d : ℝ) := by
      have hd0 : (d : ℝ) ≠ 0 := by positivity
      have hh0 : h ≠ 0 := ne_of_gt hh_pos
      field_simp [hd0, hh0]
    have hpos_hd : 0 < h / (d : ℝ) := by positivity
    linarith
  have h1_mem : (1 : ℝ) ∈ Set.Icc (p 0) (p ((d : ℝ) / h + 1)) :=
    ⟨le_of_lt hp0, le_of_lt hp_hi⟩
  obtain ⟨c, hc_icc, hpc⟩ := intermediate_value_Icc (by positivity) hp_cont h1_mem
  have hc_pos : 0 < c := by
    rcases lt_or_eq_of_le hc_icc.1 with hpos | h0
    · exact hpos
    · exfalso; rw [← h0] at hpc; linarith
  -- Construct the trapezoid `T = convexHull ℝ (B₁ ∪ B₂)`.
  let B₁ : Set (EuclideanSpace ℝ (Fin d)) := embedFloor hd1 '' F
  let B₂ : Set (EuclideanSpace ℝ (Fin d)) := (fun w => appendCoord hd1 (c • w) h) '' F
  let T : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (B₁ ∪ B₂)
  let S : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | lastCoord hd1 x ∈ Set.Icc 0 h ∧
      initCoords hd1 x ∈ (1 + (c - 1) * (lastCoord hd1 x / h)) • F}
  have hr_pos : ∀ t ∈ Set.Icc 0 h, 0 < 1 + (c - 1) * (t / h) := by
    intro t ht
    have hth0 : 0 ≤ t / h := div_nonneg ht.1 (le_of_lt hh_pos)
    have hth1 : t / h ≤ 1 := (div_le_one hh_pos).mpr ht.2
    have hEq : 1 + (c - 1) * (t / h) = (1 - t / h) + c * (t / h) := by ring
    rw [hEq]
    by_cases h1 : t / h = 0
    · rw [h1]; linarith
    · have hpos1 : 0 < t / h := lt_of_le_of_ne hth0 (Ne.symm h1)
      have hpos2 : 0 < c * (t / h) := mul_pos hc_pos hpos1
      linarith
  have hT_eq_S : T = S := by
    apply Set.Subset.antisymm
    · refine convexHull_min ?_ ?_
      · rintro x (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
        · refine ⟨?_, ?_⟩
          · rw [lastCoord_embedFloor]; exact ⟨le_rfl, le_of_lt hh_pos⟩
          · simp only [lastCoord_embedFloor, zero_div, mul_zero, add_zero, one_smul,
              initCoords_embedFloor]
            exact hw
        · refine ⟨?_, ?_⟩
          · rw [lastCoord_appendCoord]; exact ⟨le_of_lt hh_pos, le_rfl⟩
          · simp only [lastCoord_appendCoord, div_self (ne_of_gt hh_pos), mul_one,
              add_sub_cancel, initCoords_appendCoord]
            exact ⟨w, hw, rfl⟩
      · rintro x₁ ⟨ht₁, ⟨w₁, hw₁, hw₁_eq⟩⟩ x₂ ⟨ht₂, ⟨w₂, hw₂, hw₂_eq⟩⟩ a b ha hb hab
        set t₁ := lastCoord hd1 x₁
        set t₂ := lastCoord hd1 x₂
        set t := a * t₁ + b * t₂
        have ht_last : lastCoord hd1 (a • x₁ + b • x₂) = t := by
          rw [lastCoord_add, lastCoord_smul, lastCoord_smul]
        have ht_icc : t ∈ Set.Icc 0 h :=
          ⟨by nlinarith [ht₁.1, ht₂.1], by nlinarith [ht₁.2, ht₂.2]⟩
        refine ⟨ht_last ▸ ht_icc, ?_⟩
        rw [ht_last, initCoords_add, initCoords_smul, initCoords_smul, ← hw₁_eq, ← hw₂_eq]
        set r₁ := 1 + (c - 1) * (t₁ / h)
        set r₂ := 1 + (c - 1) * (t₂ / h)
        set r := 1 + (c - 1) * (t / h)
        have hr₁_pos : 0 < r₁ := hr_pos t₁ ht₁
        have hr₂_pos : 0 < r₂ := hr_pos t₂ ht₂
        have hr_eq : r = a * r₁ + b * r₂ := by
          simp only [r, r₁, r₂, t]
          calc 1 + (c - 1) * ((a * t₁ + b * t₂) / h)
              = (a + b) + (c - 1) * ((a * t₁ + b * t₂) / h) := by rw [hab]
            _ = a * (1 + (c - 1) * (t₁ / h)) + b * (1 + (c - 1) * (t₂ / h)) := by ring
        have hr_p : 0 < r := hr_pos t ht_icc
        set α' := a * r₁ / r
        set β' := b * r₂ / r
        have hα' : 0 ≤ α' := div_nonneg (mul_nonneg ha (le_of_lt hr₁_pos)) (le_of_lt hr_p)
        have hβ' : 0 ≤ β' := div_nonneg (mul_nonneg hb (le_of_lt hr₂_pos)) (le_of_lt hr_p)
        have hαβ' : α' + β' = 1 := by
          simp only [α', β']
          rw [← add_div, ← hr_eq, div_self (ne_of_gt hr_p)]
        refine ⟨α' • w₁ + β' • w₂, hF.convex hw₁ hw₂ hα' hβ' hαβ', ?_⟩
        dsimp only
        rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        have h1 : r * α' = a * r₁ := mul_div_cancel₀ _ (ne_of_gt hr_p)
        have h2 : r * β' = b * r₂ := mul_div_cancel₀ _ (ne_of_gt hr_p)
        rw [h1, h2]
    · rintro x ⟨ht, ⟨w, hw, hw_eq⟩⟩
      set s := lastCoord hd1 x / h
      have hs0 : 0 ≤ s := div_nonneg ht.1 (le_of_lt hh_pos)
      have hs1 : s ≤ 1 := (div_le_one hh_pos).mpr ht.2
      have hcomb := (convex_convexHull ℝ (B₁ ∪ B₂))
        (a := 1 - s) (b := s)
        (subset_convexHull ℝ _ (Or.inl ⟨w, hw, rfl⟩))
        (subset_convexHull ℝ _ (Or.inr ⟨w, hw, rfl⟩))
        (by linarith) hs0 (by ring)
      have hEq : (1 - s) • embedFloor hd1 w + s • appendCoord hd1 (c • w) h = x := by
        apply (splitLastEquiv hd1).injective
        simp only [map_add, map_smul, splitLastEquiv_apply, initCoords_embedFloor,
          lastCoord_embedFloor, initCoords_appendCoord, lastCoord_appendCoord,
          Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, zero_add]
        dsimp only at hw_eq
        rw [Prod.mk.injEq]
        refine ⟨?_, ?_⟩
        · rw [smul_smul, ← add_smul, ← hw_eq]
          congr 1; ring
        · exact div_mul_cancel₀ _ (ne_of_gt hh_pos)
      exact hEq ▸ hcomb
  have hT_comp : IsCompact T := by
    have hB1 : IsCompact B₁ := hF.isCompact.image (continuous_embedFloor hd1)
    have hB2 : IsCompact B₂ := by
      have hB2_eq : (fun w => appendCoord hd1 (c • w) h) =
          (splitLastEquiv hd1).symm ∘ fun w => (c • w, h) := by
        funext w
        exact (splitLastEquiv_symm_apply hd1 (c • w, h)).symm
      change IsCompact ((fun w => appendCoord hd1 (c • w) h) '' F)
      rw [hB2_eq]
      exact hF.isCompact.image ((splitLastEquiv hd1).symm.continuous.comp
        ((continuous_const_smul c).prodMk continuous_const))
    exact isCompact_convexHull_of_isCompact (hB1.union hB2)
  have hT_floor : IsFloor hd F T := by
    rw [isFloor_def]
    refine ⟨hT_comp, convex_convexHull ℝ _, fun x hx => by
      rw [hT_eq_S] at hx; exact hx.1.1, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨hxT, hx0⟩
      rw [hT_eq_S] at hxT
      have hxF : initCoords hd1 x ∈ F := by
        simpa [hx0] using hxT.2
      refine ⟨initCoords hd1 x, hxF, ?_⟩
      apply (splitLastEquiv hd1).injective
      rw [splitLastEquiv_apply, splitLastEquiv_apply, initCoords_embedFloor,
        lastCoord_embedFloor, hx0]
    · rintro ⟨w, hw, rfl⟩
      exact ⟨subset_convexHull ℝ _ (Or.inl ⟨w, hw, rfl⟩), lastCoord_embedFloor _ w⟩
  have hlayerT : ∀ t : ℝ, layerVol hd T t =
      if t ∈ Set.Icc 0 h then (1 + (c - 1) * (t / h)) ^ (d - 1) else 0 := by
    intro t
    split_ifs with ht
    · have hLt : Layer hd T t = (1 + (c - 1) * (t / h)) • F := by
        ext z
        simp only [mem_layer_iff, hT_eq_S, S, Set.mem_ofPred_eq, lastCoord_appendCoord,
          initCoords_appendCoord, ht, true_and]
      rw [layerVol_def, hLt, Measure.real, Measure.addHaar_smul]
      have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1))) = d - 1 := by simp
      have hnn := le_of_lt (hr_pos t ht)
      rw [hfin, hF.volume_eq_one, mul_one, abs_of_nonneg (pow_nonneg hnn _),
        ENNReal.toReal_ofReal (pow_nonneg hnn _)]
    · have hLt : Layer hd T t = ∅ := by
        ext z
        simp only [mem_layer_iff, hT_eq_S, S, Set.mem_ofPred_eq, lastCoord_appendCoord,
          Set.mem_empty_iff_false, iff_false]
        intro hx; exact ht hx.1
      rw [layerVol_def, hLt]
      simp
  have hT_vol : volume T = 1 := by
    have hvol_real : volume.real T = 1 := by
      rw [volume_real_eq_integral_layerVol hd hT_comp]
      have hcongr : ∫ t : ℝ, layerVol hd T t =
          ∫ t in (0 : ℝ)..h, (1 + (c - 1) * (t / h)) ^ (d - 1) := by
        rw [intervalIntegral.integral_of_le (le_of_lt hh_pos),
          ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae ?_
        have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
        filter_upwards [hne0] with t ht
        rw [hlayerT t]
        by_cases hmem : t ∈ Set.Ioc 0 h
        · rw [Set.indicator_of_mem hmem, ite_eq_left ⟨le_of_lt hmem.1, hmem.2⟩]
        · have hnot : t ∉ Set.Icc 0 h := fun hcc =>
            hmem ⟨lt_of_le_of_ne hcc.1 (Ne.symm ht), hcc.2⟩
          rw [Set.indicator_of_notMem hmem, ite_eq_right hnot]
      rw [hcongr]
      by_cases hc1 : c = 1
      · simp only [hc1, sub_self, zero_mul, add_zero, one_pow, intervalIntegral.integral_const,
          sub_zero, smul_eq_mul, mul_one]
        have hp1 : p 1 = h := by
          simp only [p, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          have hd0 : (d : ℝ) ≠ 0 := by positivity
          field_simp [hd0]
        calc h = p 1 := hp1.symm
          _ = p c := by rw [hc1]
          _ = 1 := hpc
      · have hc1_ne : c - 1 ≠ 0 := sub_ne_zero.mpr hc1
        let G : ℝ → ℝ := fun t => (h / ((d : ℝ) * (c - 1))) * (1 + (c - 1) * (t / h)) ^ d
        have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) h,
            HasDerivAt G ((1 + (c - 1) * (t / h)) ^ (d - 1)) t := by
          intro t _
          have hd0 : (d : ℝ) ≠ 0 := by positivity
          have hh0 : h ≠ 0 := ne_of_gt hh_pos
          have hu : HasDerivAt (fun s => 1 + (c - 1) * (s / h)) ((c - 1) * (1 / h)) t :=
            (((hasDerivAt_id t).div_const h).const_mul (c - 1)).const_add (1 : ℝ)
          have hpow := (hu.pow d).const_mul (h / ((d : ℝ) * (c - 1)))
          convert hpow using 1
          field_simp [hd0, hh0, hc1_ne]
        have hInt : IntervalIntegrable
            (fun t => (1 + (c - 1) * (t / h)) ^ (d - 1)) volume 0 h :=
          ((continuous_const.add (continuous_const.mul
            (continuous_id.div_const h))).pow (d - 1)).intervalIntegrable 0 h
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hInt]
        have hgeom : (∑ j ∈ Finset.range d, c ^ j) * (c - 1) = c ^ d - 1 := geom_sum_mul c d
        have hd0 : (d : ℝ) ≠ 0 := by positivity
        have hh0 : h ≠ 0 := ne_of_gt hh_pos
        simp only [G, div_self hh0, mul_one, add_sub_cancel, zero_div, mul_zero, add_zero, one_pow]
        calc (h / ((d : ℝ) * (c - 1))) * c ^ d - (h / ((d : ℝ) * (c - 1)))
            = (h / ((d : ℝ) * (c - 1))) * (c ^ d - 1) := by ring
          _ = (h / ((d : ℝ) * (c - 1))) * ((∑ j ∈ Finset.range d, c ^ j) * (c - 1)) := by
              rw [hgeom]
          _ = p c := by
              simp only [p]
              field_simp [hd0, hc1_ne]
          _ = 1 := hpc
    have hfin : volume T ≠ ∞ := hT_comp.measure_lt_top.ne
    rw [← ENNReal.ofReal_toReal hfin]
    change ENNReal.ofReal (volume.real T) = 1
    rw [hvol_real, ENNReal.ofReal_one]
  have hT_ccsf : T ∈ CCSF hd F := (mem_ccsf_iff hd F T).mpr ⟨hT_floor, hT_vol⟩
  refine ⟨T, hT_ccsf, ?_⟩
  rw [Q_two_eq_one_sub_two_expect_height hF hT_ccsf]
  have hle_int : ∫ u in T, lastCoord hd1 u / (d : ℝ) ≤ h / (d : ℝ) := by
    have hInt1 : IntegrableOn (fun u => lastCoord hd1 u / (d : ℝ)) T :=
      ((continuous_lastCoord hd1).div_const (d : ℝ)).continuousOn.integrableOn_compact hT_comp
    have hInt2 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) => h / (d : ℝ)) T :=
      integrableOn_const (by simp [hT_comp.measure_lt_top.ne])
    have hmono := setIntegral_mono_on hInt1 hInt2 hT_comp.measurableSet fun u hu => by
      rw [hT_eq_S] at hu
      exact div_le_div_of_nonneg_right hu.1.2 (by positivity)
    rw [setIntegral_const, smul_eq_mul, Measure.real, hT_vol, ENNReal.toReal_one, one_mul] at hmono
    exact hmono
  have h2h : 2 * (h / (d : ℝ)) = 2 * h / (d : ℝ) := by ring
  linarith

/-- Theorem `theo:CCSF` (`arkiv_version.tex:411-415`): optimization of `Q_K(2)` in `CCSF(F)`.
For every `K ∈ CCSF(F)` and every unit mountain `M`, `Q_M(2) ≤ Q_K(2) < 1`; moreover, for every
`α > 0` there exists `K ∈ CCSF(F)` with `1 - α ≤ Q_K(2)`, and no `K ∈ CCSF(F)` achieves
`Q_K(2) = 1`. -/
theorem theo_ccsf {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F)
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsUnitMountain hd F M) :
    (∀ K ∈ CCSF hd F, QFloor hd F M 2 ≤ QFloor hd F K 2 ∧ QFloor hd F K 2 < 1) ∧
      (∀ α : ℝ, 0 < α → ∃ K ∈ CCSF hd F, 1 - α ≤ QFloor hd F K 2) ∧
      (¬ ∃ K ∈ CCSF hd F, QFloor hd F K 2 = 1) := by
  refine ⟨fun K hK => ⟨Q_two_unitMountain_le hF hK hM, Q_two_lt_one hF hK⟩,
    fun α hα => exists_ccsf_Q_two_ge hF hα, ?_⟩
  rintro ⟨K, hK, hEq⟩
  exact ne_of_lt (Q_two_lt_one hF hK) hEq

end

end Papers.arxiv_2411_08456
