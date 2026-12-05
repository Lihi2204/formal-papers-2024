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
public import Papers.arxiv_2410_12072.Normalization
public import Papers.arxiv_2410_12072.OneDimIntegral

import TauCeti.Analysis.InnerProductSpace.LinearIsometry

/-!
# Section Endpoint Bounds, Central Slice Bounds, and the Linear Comparison Profile

Section-2 geometric estimates and comparison profile for Luca Tanganelli Castrillón,
*An improved stability result for Grünbaum's inequality* (`arXiv:2410.12072`), proved in Lean with
standard Lean axioms:

1. **Support and central-slice bounds**: for any normalized compact convex body `K` along unit
   direction `e` in dimension `n ≥ 2`, `supportMax e K - supportMin e K ≤ n`,
   `-n < supportMin e K < -1 / 3 < 1 / 3 < supportMax e K < n`, and
   `1 / (3 * n) ≤ sectionVol e K 0 ≤ 1`.
2. **Linear comparison profile**: definitions `modelRight` (`b'`), `modelLeft`
   (`a'`), and `modelRad` (`c`), together with their positivity/sign properties, exact
   halfline and total integrals of `c(x) ^ (n - 1)`, and the upper bound `b' ≤ 3 * n ^ 2`.
3. **Order and crossing properties**: `a ≤ a'`, `b ≤ b'`, `sectionRad e K ≤ c` on `[a', 0]`, and
   the sharp crossing property on `[0, b]` (over `[0, v]` and `(v, b]`), together with a witness
   on `symmHalfCube2` showing why `[v, b]` cannot be closed in the flat-face case.

## Main declarations (inside `Papers.arxiv_2410_12072`)

- **Support and central-slice bounds**: `IsNormalizedBody.grunbaumConst_le_halfspace_nonneg`,
  `IsNormalizedBody.grunbaumConst_le_halfspace_nonpos`,
  `IsNormalizedBody.one_div_three_lt_halfspace_nonneg`,
  `IsNormalizedBody.halfspace_nonneg_lt_one`,
  `IsNormalizedBody.supportMax_sub_supportMin_le`,
  `IsNormalizedBody.one_div_three_lt_supportMax`,
  `IsNormalizedBody.supportMin_lt_neg_one_div_three`,
  `IsNormalizedBody.supportMax_lt_finrank`,
  `IsNormalizedBody.neg_finrank_lt_supportMin`,
  `IsNormalizedBody.one_div_three_mul_finrank_le_sectionVol_zero`,
  `IsNormalizedBody.sectionVol_zero_pos`, `IsNormalizedBody.sectionRad_zero_pos`,
  `IsNormalizedBody.sectionRad_zero_le_one`.
- **Linear comparison profile**: `modelRight`, `modelRight_def`,
  `modelLeft`, `modelLeft_def`, `modelRad`, `modelRad_def`,
  `modelRad_of_mem`, `modelRad_of_notMem`, `modelRad_nonneg`,
  `IsNormalizedBody.modelRight_pos`, `IsNormalizedBody.one_div_three_lt_modelRight`,
  `IsNormalizedBody.modelRight_le_three_mul_finrank_sq`,
  `IsNormalizedBody.modelLeft_lt_zero`, `IsNormalizedBody.modelLeft_lt_modelRight`,
  `IsNormalizedBody.modelRad_zero`, `IsNormalizedBody.setIntegral_Icc_modelRad_pow`,
  `IsNormalizedBody.setIntegral_Icc_zero_modelRight_modelRad_pow`,
  `IsNormalizedBody.setIntegral_Icc_modelLeft_modelRight_modelRad_pow`,
  `IsNormalizedBody.setIntegral_Icc_modelLeft_zero_modelRad_pow`,
  `integrable_modelRad_pow`, `integrable_mul_modelRad_pow`,
  `IsNormalizedBody.integral_modelRad_pow`,
  `IsNormalizedBody.modelRad_pow_le_three_mul_finrank`.
- **Order, crossing, and flat-face witness**: `IsNormalizedBody.supportMax_le_modelRight`,
  `IsNormalizedBody.exists_mem_Ioc_modelRad_le_sectionRad`,
  `IsNormalizedBody.supportMin_le_modelLeft`,
  `IsNormalizedBody.sectionRad_le_modelRad_of_mem_left`,
  `IsNormalizedBody.exists_crossing_sectionRad_modelRad`,
  `IsNormalizedBody.sectionRad_le_modelRad_of_gt`, `modelRight_symmHalfCube2`,
  `modelLeft_symmHalfCube2`, `modelRad_symmHalfCube2_of_mem`,
  `not_exists_closed_crossing_symmHalfCube2`.

## Source correspondence

`main.tex`, Section 2:
- Lemma `\ref{abbounds}` (lines 201–215): `IsNormalizedBody.supportMax_sub_supportMin_le`,
  `IsNormalizedBody.one_div_three_lt_supportMax`,
  `IsNormalizedBody.supportMin_lt_neg_one_div_three`,
  `IsNormalizedBody.supportMax_lt_finrank`,
  `IsNormalizedBody.neg_finrank_lt_supportMin`.
- Lemma `\ref{k0bound}` (lines 216–221):
  `IsNormalizedBody.one_div_three_mul_finrank_le_sectionVol_zero`.
- Definition and Proposition `\ref{propdefi2}` (lines 228–255): `modelRight`,
  `modelLeft`, `modelRad`, and items (1)–(5).
- Proposition `\ref{aborder}` (lines 261–275): `IsNormalizedBody.supportMin_le_modelLeft`,
  `IsNormalizedBody.supportMax_le_modelRight`,
  `IsNormalizedBody.sectionRad_le_modelRad_of_mem_left`,
  `IsNormalizedBody.exists_crossing_sectionRad_modelRad`.
- Equation `\eqref{bprimebound}` (lines 277–280):
  `IsNormalizedBody.modelRight_le_three_mul_finrank_sq`.

## Formalization Notes

* `main.tex`, Proposition `\ref{aborder}` (lines 262 and 267):
  asserts `g(x) ≤ c(x)` on the closed interval `[v, b]` for some `v ∈ (0, b]`. On
  `symmHalfCube2 = [-1/2, 1/2]^2`, which satisfies all hypotheses `(H1)–(H4)` along
  `e₀Two`, `g(x) = 1 > 1 - x = c(x)` holds on all of `[0, 1/2]`, forcing `v = 1/2 = b`
  where `g(b) = 1 > 1/2 = c(b)` (`not_exists_closed_crossing_symmHalfCube2`). Replacing
  `[v, b]` by `(v, b]` gives the sharp statement
  `IsNormalizedBody.exists_crossing_sectionRad_modelRad`.
-/

@[expose] public section

namespace Papers.arxiv_2410_12072

open Convex MeasureTheory Set
open scoped ENNReal Pointwise RealInnerProductSpace

section HalfspaceAndEndpointBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma volume_hyperplane_eq_zero_norm {e : E} (he : ‖e‖ = 1) :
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

private lemma volumeReal_split_at_height {K : Set E} (hK_comp : IsCompact K)
    {e : E} (he : ‖e‖ = 1) (c : ℝ) :
    volume.real {x ∈ K | ⟪e, x⟫ ≤ c} + volume.real {x ∈ K | c ≤ ⟪e, x⟫} = volume.real K := by
  let A := {x ∈ K | ⟪e, x⟫ ≤ c}
  let B := {x ∈ K | c ≤ ⟪e, x⟫}
  have hK_fin : volume K ≠ ⊤ := hK_comp.measure_lt_top.ne
  have hA_fin : volume A ≠ ⊤ := ne_top_of_le_ne_top hK_fin (measure_mono fun _ hx ↦ hx.1)
  have hB_fin : volume B ≠ ⊤ := ne_top_of_le_ne_top hK_fin (measure_mono fun _ hx ↦ hx.1)
  have hB_meas : MeasurableSet B := by
    have hcont : Continuous (fun x : E ↦ ⟪e, x⟫) := continuous_const.inner continuous_id
    exact hK_comp.isClosed.measurableSet.inter (isClosed_le continuous_const hcont).measurableSet
  have hunion : A ∪ B = K := by
    ext x
    simp only [A, B, mem_union, mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦
      (le_total ⟪e, x⟫ c).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩)⟩
  have hinter : volume (A ∩ B) = 0 := by
    have hsub : A ∩ B ⊆ c • e +ᵥ {y : E | ⟪e, y⟫ = 0} := fun x ⟨hA, hB⟩ ↦ by
      have h0 : ⟪e, x⟫ = c := le_antisymm hA.2 hB.2
      refine ⟨x - c • e, ?_, by simp [vadd_eq_add]⟩
      change ⟪e, x - c • e⟫ = 0
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one, h0,
        sub_self]
    exact measure_mono_null hsub (by rw [measure_vadd, volume_hyperplane_eq_zero_norm he])
  have hvol := measure_union_add_inter (μ := volume) A hB_meas
  rw [hunion, hinter, add_zero] at hvol
  have hreal := congrArg ENNReal.toReal hvol
  rw [ENNReal.toReal_add hA_fin hB_fin] at hreal
  exact hreal.symm

/-- Grünbaum lower bound on the positive halfspace of a normalized body. -/
theorem IsNormalizedBody.grunbaumConst_le_halfspace_nonneg {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) :
    grunbaumConst (Module.finrank ℝ E) ≤ volume.real {x ∈ K | 0 ≤ ⟪e, x⟫} := by
  have h := grunbaum_halfspace_volume (by omega : 1 ≤ Module.finrank ℝ E) hK.convex hK.isCompact
    hK.volumeReal_pos hK.ne_zero
  rw [hK.volumeReal_eq_one, hK.barycenter_eq_zero, mul_one, ← grunbaumConst_def] at h
  simpa [sub_zero] using h

/-- Grünbaum lower bound on the nonpositive halfspace of a normalized body. -/
theorem IsNormalizedBody.grunbaumConst_le_halfspace_nonpos {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) :
    grunbaumConst (Module.finrank ℝ E) ≤ volume.real {x ∈ K | ⟪e, x⟫ ≤ 0} := by
  have h := grunbaum_halfspace_volume_nonpos (by omega : 1 ≤ Module.finrank ℝ E) hK.convex
    hK.isCompact hK.volumeReal_pos hK.ne_zero
  rw [hK.volumeReal_eq_one, hK.barycenter_eq_zero, mul_one, ← grunbaumConst_def] at h
  simpa [sub_zero] using h

/-- Strict dimension-free lower bound `1 / 3 < volume.real {x ∈ K | 0 ≤ ⟪e, x⟫}`. -/
theorem IsNormalizedBody.one_div_three_lt_halfspace_nonneg {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) :
    (1 : ℝ) / 3 < volume.real {x ∈ K | 0 ≤ ⟪e, x⟫} :=
  (one_div_three_lt_grunbaumConst (by omega)).trans_le (hK.grunbaumConst_le_halfspace_nonneg hd)

/-- Strict upper bound `volume.real {x ∈ K | 0 ≤ ⟪e, x⟫} < 1` for a normalized body. -/
theorem IsNormalizedBody.halfspace_nonneg_lt_one {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) :
    volume.real {x ∈ K | 0 ≤ ⟪e, x⟫} < 1 := by
  have hneg := (one_div_three_lt_grunbaumConst (by omega)).trans_le
    (hK.grunbaumConst_le_halfspace_nonpos hd)
  linarith [hK.volumeReal_halfspace_add_halfspace_eq_one]

/-- Support length bound `supportMax e K - supportMin e K ≤ Module.finrank ℝ E` for a normalized
body. -/
theorem IsNormalizedBody.supportMax_sub_supportMin_le {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) :
    supportMax e K - supportMin e K ≤ (Module.finrank ℝ E : ℝ) := by
  set a := supportMin e K
  set b := supportMax e K
  set n := Module.finrank ℝ E
  obtain ⟨x₁, hx₁_mem, hx₁_vol⟩ := hK.exists_mem_Icc_sectionVol_eq_one
  obtain ⟨y_a, hy_a⟩ :=
    exists_mem_hyperplaneSlice_supportMin hK.isCompact hK.nonempty hK.norm_eq_one
  obtain ⟨y_b, hy_b⟩ :=
    exists_mem_hyperplaneSlice_supportMax hK.isCompact hK.nonempty hK.norm_eq_one
  let S_a : E := (y_a : E) + a • e
  let S_b : E := (y_b : E) + b • e
  have hSa_mem : S_a ∈ K := (mem_hyperplaneSlice_iff).mp hy_a
  have hSb_mem : S_b ∈ K := (mem_hyperplaneSlice_iff).mp hy_b
  have hSa_in : ⟪e, S_a⟫ = a := TauCeti.inner_add_smul e hK.norm_eq_one y_a a
  have hSb_in : ⟪e, S_b⟫ = b := TauCeti.inner_add_smul e hK.norm_eq_one y_b b
  let φ : (ℝ ∙ e)ᗮ →ᵃ[ℝ] E :=
    { toFun := fun y ↦ (y : E) + x₁ • e
      linear := Submodule.subtype (ℝ ∙ e)ᗮ
      map_vadd' := fun y w ↦ by simp [vadd_eq_add]; abel }
  let B₀ := hyperplaneSlice e K x₁
  let B : Set E := φ '' B₀
  have hB₀_comp : IsCompact B₀ := isCompact_hyperplaneSlice hK.isCompact x₁
  have hB₀_conv : Convex ℝ B₀ := convex_hyperplaneSlice hK.convex x₁
  have hB₀_ne : B₀.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have h0 : sectionVol e K x₁ = 0 := by
      rw [sectionVol_def, show hyperplaneSlice e K x₁ = ∅ from hemp, measureReal_empty]
    linarith
  have hB_sub_K : B ⊆ K := by
    rintro _ ⟨y, hy, rfl⟩
    exact (mem_hyperplaneSlice_iff).mp hy
  have hB_sub_hp : B ⊆ {x | ⟪e, x⟫ = x₁} := by
    rintro _ ⟨y, _, rfl⟩
    exact TauCeti.inner_add_smul e hK.norm_eq_one y x₁
  have hB_comp : IsCompact B := hB₀_comp.image (continuous_subtype_val.add continuous_const)
  have hB_conv : Convex ℝ B := hB₀_conv.affine_image φ
  have hB_ne : B.Nonempty := hB₀_ne.image φ
  have hB_slice : hyperplaneSlice e B x₁ = B₀ := by
    ext y
    simp only [mem_hyperplaneSlice_iff, B, φ, AffineMap.coe_mk, mem_image]
    constructor
    · rintro ⟨z, hz, hzx⟩
      have hzy : z = y := Subtype.ext (by simpa using hzx)
      rwa [← hzy]
    · intro hy
      exact ⟨y, hy, rfl⟩
  have hB_vol : sectionVol e B x₁ = 1 := by
    rw [sectionVol_def, hB_slice, ← sectionVol_def, hx₁_vol]
  let K₁ : Set E := {x ∈ K | ⟪e, x⟫ ≤ x₁}
  let K₂ : Set E := {x ∈ K | x₁ ≤ ⟪e, x⟫}
  have hK₁_conv : Convex ℝ K₁ := by
    change Convex ℝ (K ∩ {x : E | ⟪e, x⟫ ≤ x₁})
    refine hK.convex.inter fun x hx y hy c d hc hd hcd ↦ ?_
    change ⟪e, c • x + d • y⟫ ≤ x₁
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have hcx : c * ⟪e, x⟫ ≤ c * x₁ := mul_le_mul_of_nonneg_left hx hc
    have hdy : d * ⟪e, y⟫ ≤ d * x₁ := mul_le_mul_of_nonneg_left hy hd
    calc c * ⟪e, x⟫ + d * ⟪e, y⟫ ≤ c * x₁ + d * x₁ := add_le_add hcx hdy
      _ = (c + d) * x₁ := by ring
      _ = x₁ := by rw [hcd, one_mul]
  have hK₂_conv : Convex ℝ K₂ := by
    change Convex ℝ (K ∩ {x : E | x₁ ≤ ⟪e, x⟫})
    refine hK.convex.inter fun x hx y hy c d hc hd hcd ↦ ?_
    change x₁ ≤ ⟪e, c • x + d • y⟫
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have hcx : c * x₁ ≤ c * ⟪e, x⟫ := mul_le_mul_of_nonneg_left hx hc
    have hdy : d * x₁ ≤ d * ⟪e, y⟫ := mul_le_mul_of_nonneg_left hy hd
    calc x₁ = (c + d) * x₁ := by rw [hcd, one_mul]
      _ = c * x₁ + d * x₁ := by ring
      _ ≤ c * ⟪e, x⟫ + d * ⟪e, y⟫ := add_le_add hcx hdy
  have hC₁_sub : convexHull ℝ (insert S_a B) ⊆ K₁ := by
    refine convexHull_min (insert_subset_iff.mpr ⟨⟨hSa_mem, hSa_in.le.trans hx₁_mem.1⟩, ?_⟩)
      hK₁_conv
    intro x hx
    exact ⟨hB_sub_K hx, (hB_sub_hp hx).le⟩
  have hC₂_sub : convexHull ℝ (insert S_b B) ⊆ K₂ := by
    refine convexHull_min (insert_subset_iff.mpr ⟨⟨hSb_mem, hx₁_mem.2.trans hSb_in.ge⟩, ?_⟩)
      hK₂_conv
    intro x hx
    exact ⟨hB_sub_K hx, (hB_sub_hp hx).ge⟩
  have hK₁_fin : volume K₁ ≠ ⊤ :=
    ne_top_of_le_ne_top hK.isCompact.measure_lt_top.ne (measure_mono fun _ hx ↦ hx.1)
  have hK₂_fin : volume K₂ ≠ ⊤ :=
    ne_top_of_le_ne_top hK.isCompact.measure_lt_top.ne (measure_mono fun _ hx ↦ hx.1)
  have hvol1 : volume.real (convexHull ℝ (insert S_a B)) = (x₁ - a) / (n : ℝ) := by
    rw [volume_real_cone hK.norm_eq_one hB_sub_hp hB_comp hB_conv hB_ne, hB_vol, one_mul,
      hSa_in, abs_of_nonpos (sub_nonpos.mpr hx₁_mem.1), neg_sub]
  have hvol2 : volume.real (convexHull ℝ (insert S_b B)) = (b - x₁) / (n : ℝ) := by
    rw [volume_real_cone hK.norm_eq_one hB_sub_hp hB_comp hB_conv hB_ne, hB_vol, one_mul,
      hSb_in, abs_of_nonneg (sub_nonneg.mpr hx₁_mem.2)]
  have hle1 : (x₁ - a) / (n : ℝ) ≤ volume.real K₁ := hvol1 ▸ measureReal_mono hC₁_sub hK₁_fin
  have hle2 : (b - x₁) / (n : ℝ) ≤ volume.real K₂ := hvol2 ▸ measureReal_mono hC₂_sub hK₂_fin
  have hsplit := volumeReal_split_at_height hK.isCompact hK.norm_eq_one x₁
  rw [hK.volumeReal_eq_one] at hsplit
  have hsum : (b - a) / (n : ℝ) ≤ 1 := by
    calc (b - a) / (n : ℝ) = (x₁ - a) / (n : ℝ) + (b - x₁) / (n : ℝ) := by ring
      _ ≤ volume.real K₁ + volume.real K₂ := add_le_add hle1 hle2
      _ = 1 := hsplit
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  exact (div_le_one hn_pos).mp hsum

/-- Strict lower bound `1 / 3 < supportMax e K` for a normalized body. -/
theorem IsNormalizedBody.one_div_three_lt_supportMax {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) :
    (1 : ℝ) / 3 < supportMax e K := by
  have hgrun := hK.one_div_three_lt_halfspace_nonneg hd
  rw [hK.volumeReal_halfspace_nonneg_eq] at hgrun
  have hint_le : ∫ x in Icc (0 : ℝ) (supportMax e K), sectionVol e K x ≤
      ∫ _ in Icc (0 : ℝ) (supportMax e K), (1 : ℝ) := by
    refine setIntegral_mono_on (integrable_sectionVol hK.isCompact hK.norm_eq_one).integrableOn
      (continuousOn_const.integrableOn_Icc) measurableSet_Icc fun x _ ↦ hK.sectionVol_le_one x
  have hconst : ∫ _ in Icc (0 : ℝ) (supportMax e K), (1 : ℝ) = supportMax e K := by
    rw [setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc_of_le hK.zero_lt_supportMax.le, sub_zero]
  linarith

/-- Strict upper bound `supportMin e K < -1 / 3` for a normalized body. -/
theorem IsNormalizedBody.supportMin_lt_neg_one_div_three {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) :
    supportMin e K < -(1 : ℝ) / 3 := by
  have hq := (one_div_three_lt_grunbaumConst (by omega)).trans_le
    (hK.grunbaumConst_le_halfspace_nonpos hd)
  rw [hK.volumeReal_halfspace_nonpos_eq] at hq
  have hint_le : ∫ x in Icc (supportMin e K) (0 : ℝ), sectionVol e K x ≤
      ∫ _ in Icc (supportMin e K) (0 : ℝ), (1 : ℝ) := by
    refine setIntegral_mono_on (integrable_sectionVol hK.isCompact hK.norm_eq_one).integrableOn
      (continuousOn_const.integrableOn_Icc) measurableSet_Icc fun x _ ↦ hK.sectionVol_le_one x
  have hconst : ∫ _ in Icc (supportMin e K) (0 : ℝ), (1 : ℝ) = -supportMin e K := by
    rw [setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc_of_le hK.supportMin_lt_zero.le, zero_sub]
  linarith

/-- Strict upper bound `supportMax e K < Module.finrank ℝ E` for a normalized body. -/
theorem IsNormalizedBody.supportMax_lt_finrank {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) :
    supportMax e K < (Module.finrank ℝ E : ℝ) := by
  linarith [hK.supportMax_sub_supportMin_le hd, hK.supportMin_lt_neg_one_div_three hd]

/-- Strict lower bound `-(Module.finrank ℝ E : ℝ) < supportMin e K` for a normalized body. -/
theorem IsNormalizedBody.neg_finrank_lt_supportMin {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) :
    -(Module.finrank ℝ E : ℝ) < supportMin e K := by
  linarith [hK.supportMax_sub_supportMin_le hd, hK.one_div_three_lt_supportMax hd]

private lemma concaveOn_le_at_zero_left_or_right {a b : ℝ} {g : ℝ → ℝ}
    (ha : a < 0) (hb : 0 < b) (hg : ConcaveOn ℝ (Icc a b) g) :
    (∀ x ∈ Icc 0 b, g x ≤ g 0) ∨ (∀ x ∈ Icc a 0, g x ≤ g 0) := by
  by_cases hright : ∀ x ∈ Icc 0 b, g x ≤ g 0
  · exact Or.inl hright
  · right
    push Not at hright
    obtain ⟨x₁, hx₁_mem, hx₁_gt⟩ := hright
    have hx₁_pos : 0 < x₁ := lt_of_le_of_ne hx₁_mem.1 (fun h ↦ by linarith [h ▸ hx₁_gt])
    intro x₂ hx₂_mem
    rcases eq_or_lt_of_le hx₂_mem.2 with rfl | hx₂_neg
    · exact le_rfl
    · have hx₁_ab : x₁ ∈ Icc a b := ⟨ha.le.trans hx₁_pos.le, hx₁_mem.2⟩
      have hx₂_ab : x₂ ∈ Icc a b := ⟨hx₂_mem.1, hx₂_neg.le.trans hb.le⟩
      have hden : 0 < x₁ - x₂ := by linarith
      have hα : 0 ≤ x₁ / (x₁ - x₂) := div_nonneg hx₁_pos.le hden.le
      have hβ : 0 ≤ (-x₂) / (x₁ - x₂) := div_nonneg (by linarith) hden.le
      have hsum : x₁ / (x₁ - x₂) + (-x₂) / (x₁ - x₂) = 1 := by
        rw [← add_div, ← sub_eq_add_neg, div_self hden.ne']
      have hcomb : (x₁ / (x₁ - x₂)) • x₂ + ((-x₂) / (x₁ - x₂)) • x₁ = 0 := by
        simp only [smul_eq_mul]
        field_simp [hden.ne']
        ring
      have hconc := hg.2 hx₂_ab hx₁_ab hα hβ hsum
      rw [hcomb] at hconc
      simp only [smul_eq_mul] at hconc
      have hmul := mul_le_mul_of_nonneg_left hconc hden.le
      have hrew : (x₁ - x₂) * (x₁ / (x₁ - x₂) * g x₂ + -x₂ / (x₁ - x₂) * g x₁) =
          x₁ * g x₂ + (-x₂) * g x₁ := by
        field_simp [hden.ne']
      rw [hrew] at hmul
      nlinarith

/-- Lower bound `1 / (3 * n) ≤ sectionVol e K 0` for a normalized body in dimension `n ≥ 2`. -/
theorem IsNormalizedBody.one_div_three_mul_finrank_le_sectionVol_zero {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) :
    1 / (3 * (Module.finrank ℝ E : ℝ)) ≤ sectionVol e K 0 := by
  set a := supportMin e K
  set b := supportMax e K
  set n := Module.finrank ℝ E
  have ha : a < 0 := hK.supportMin_lt_zero
  have hb : 0 < b := hK.zero_lt_supportMax
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hconc := concaveOn_sectionRad hK.convex hK.isCompact hK.norm_eq_one
  rcases concaveOn_le_at_zero_left_or_right ha hb hconc with hright | hleft
  · have hgrun := hK.one_div_three_lt_halfspace_nonneg hd
    rw [hK.volumeReal_halfspace_nonneg_eq] at hgrun
    have hvol_le : ∀ x ∈ Icc 0 b, sectionVol e K x ≤ sectionVol e K 0 := fun x hx ↦ by
      rw [← sectionRad_pow_eq hd K x, ← sectionRad_pow_eq hd K 0]
      exact pow_le_pow_left₀ (sectionRad_nonneg e K x) (hright x hx) (n - 1)
    have hint_le : ∫ x in Icc (0 : ℝ) b, sectionVol e K x ≤
        ∫ _ in Icc (0 : ℝ) b, sectionVol e K 0 :=
      setIntegral_mono_on (integrable_sectionVol hK.isCompact hK.norm_eq_one).integrableOn
        continuousOn_const.integrableOn_Icc measurableSet_Icc hvol_le
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hb.le, sub_zero] at hint_le
    have hb_le : b ≤ n := (hK.supportMax_lt_finrank hd).le
    have hn_le : (1 : ℝ) / 3 ≤ (n : ℝ) * sectionVol e K 0 := by
      calc (1 : ℝ) / 3 ≤ ∫ x in Icc (0 : ℝ) b, sectionVol e K x := hgrun.le
        _ ≤ b * sectionVol e K 0 := hint_le
        _ ≤ (n : ℝ) * sectionVol e K 0 :=
          mul_le_mul_of_nonneg_right hb_le (sectionVol_nonneg e K 0)
    rw [div_le_iff₀ (by positivity)]
    linarith
  · have hq := (one_div_three_lt_grunbaumConst (by omega)).trans_le
      (hK.grunbaumConst_le_halfspace_nonpos hd)
    rw [hK.volumeReal_halfspace_nonpos_eq] at hq
    have hvol_le : ∀ x ∈ Icc a 0, sectionVol e K x ≤ sectionVol e K 0 := fun x hx ↦ by
      rw [← sectionRad_pow_eq hd K x, ← sectionRad_pow_eq hd K 0]
      exact pow_le_pow_left₀ (sectionRad_nonneg e K x) (hleft x hx) (n - 1)
    have hint_le : ∫ x in Icc a (0 : ℝ), sectionVol e K x ≤
        ∫ _ in Icc a (0 : ℝ), sectionVol e K 0 :=
      setIntegral_mono_on (integrable_sectionVol hK.isCompact hK.norm_eq_one).integrableOn
        continuousOn_const.integrableOn_Icc measurableSet_Icc hvol_le
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le ha.le, zero_sub] at hint_le
    have ha_le : -a ≤ n := by linarith [hK.neg_finrank_lt_supportMin hd]
    have hn_le : (1 : ℝ) / 3 ≤ (n : ℝ) * sectionVol e K 0 := by
      calc (1 : ℝ) / 3 ≤ ∫ x in Icc a (0 : ℝ), sectionVol e K x := hq.le
        _ ≤ (-a) * sectionVol e K 0 := hint_le
        _ ≤ (n : ℝ) * sectionVol e K 0 :=
          mul_le_mul_of_nonneg_right ha_le (sectionVol_nonneg e K 0)
    rw [div_le_iff₀ (by positivity)]
    linarith

/-- Strict positivity of the central slice volume `sectionVol e K 0`. -/
theorem IsNormalizedBody.sectionVol_zero_pos {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) :
    0 < sectionVol e K 0 := by
  have hn_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr (by omega)
  exact lt_of_lt_of_le (by positivity) (hK.one_div_three_mul_finrank_le_sectionVol_zero hd)

/-- Strict positivity of the central section radius `sectionRad e K 0`. -/
theorem IsNormalizedBody.sectionRad_zero_pos {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) :
    0 < sectionRad e K 0 := by
  rw [sectionRad_def]
  exact Real.rpow_pos_of_pos (hK.sectionVol_zero_pos hd) _

/-- Upper bound `sectionRad e K 0 ≤ 1` for a normalized body. -/
theorem IsNormalizedBody.sectionRad_zero_le_one {e : E} {K : Set E}
    (hK : IsNormalizedBody e K) : sectionRad e K 0 ≤ 1 :=
  hK.sectionRad_le_one 0

end HalfspaceAndEndpointBounds

/-! ### 2. Linear comparison profile `c` (`modelLeft`, `modelRight`, `modelRad`) -/

section ComparisonProfile

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Right endpoint `b' = (n / |K_0|) * |K ∩ H^+|` of the linear comparison cone profile. -/
noncomputable def modelRight (e : E) (K : Set E) : ℝ :=
  (Module.finrank ℝ E : ℝ) / sectionVol e K 0 * volume.real {x ∈ K | 0 ≤ ⟪e, x⟫}

/-- Definitional unfolding lemma for `modelRight`. -/
theorem modelRight_def (e : E) (K : Set E) :
    modelRight e K =
      (Module.finrank ℝ E : ℝ) / sectionVol e K 0 * volume.real {x ∈ K | 0 ≤ ⟪e, x⟫} :=
  rfl

/-- Left endpoint `a' = b' - (n * (b') ^ (n - 1) / |K_0|) ^ (1 / n)` of the comparison cone
profile. -/
noncomputable def modelLeft (e : E) (K : Set E) : ℝ :=
  modelRight e K -
    ((Module.finrank ℝ E : ℝ) * modelRight e K ^ (Module.finrank ℝ E - 1) / sectionVol e K 0) ^
      (1 / (Module.finrank ℝ E : ℝ))

/-- Definitional unfolding lemma for `modelLeft`. -/
theorem modelLeft_def (e : E) (K : Set E) :
    modelLeft e K =
      modelRight e K -
        ((Module.finrank ℝ E : ℝ) * modelRight e K ^ (Module.finrank ℝ E - 1) /
          sectionVol e K 0) ^ (1 / (Module.finrank ℝ E : ℝ)) :=
  rfl

/-- Linear comparison section-radius profile `c(x) = g(0) * (b' - x) / b'`, extended by `0`
outside `[a', b']`. -/
noncomputable def modelRad (e : E) (K : Set E) (x : ℝ) : ℝ :=
  if x ∈ Icc (modelLeft e K) (modelRight e K) then
    sectionRad e K 0 * (modelRight e K - x) / modelRight e K
  else 0

/-- Definitional unfolding lemma for `modelRad`. -/
theorem modelRad_def (e : E) (K : Set E) (x : ℝ) :
    modelRad e K x =
      if x ∈ Icc (modelLeft e K) (modelRight e K) then
        sectionRad e K 0 * (modelRight e K - x) / modelRight e K
      else 0 :=
  rfl

/-- Evaluation of `modelRad` on `[modelLeft e K, modelRight e K]`. -/
@[simp, grind =]
theorem modelRad_of_mem {e : E} {K : Set E} {x : ℝ}
    (hx : x ∈ Icc (modelLeft e K) (modelRight e K)) :
    modelRad e K x = sectionRad e K 0 * (modelRight e K - x) / modelRight e K := by
  simp [modelRad_def, hx]

/-- Evaluation of `modelRad` outside `[modelLeft e K, modelRight e K]`. -/
@[simp, grind =]
theorem modelRad_of_notMem {e : E} {K : Set E} {x : ℝ}
    (hx : x ∉ Icc (modelLeft e K) (modelRight e K)) :
    modelRad e K x = 0 := by
  simp [modelRad_def, hx]

/-- Nonnegativity of `modelRight` unconditionally. -/
theorem modelRight_nonneg (e : E) (K : Set E) : 0 ≤ modelRight e K := by
  rw [modelRight_def]
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (sectionVol_nonneg e K 0)) measureReal_nonneg

/-- Nonnegativity of `modelRad` everywhere on `ℝ`. -/
theorem modelRad_nonneg (e : E) (K : Set E) (x : ℝ) : 0 ≤ modelRad e K x := by
  rw [modelRad_def]
  split_ifs with hx
  · exact div_nonneg (mul_nonneg (sectionRad_nonneg e K 0) (sub_nonneg.mpr hx.2))
      (modelRight_nonneg e K)
  · exact le_rfl

/-- Positivity of `modelRight e K` for a normalized body in dimension `n ≥ 2`. -/
theorem IsNormalizedBody.modelRight_pos {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) :
    0 < modelRight e K := by
  rw [modelRight_def]
  have hn : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr (by omega)
  have hk0 : 0 < sectionVol e K 0 := hK.sectionVol_zero_pos hd
  have hpos : 0 < volume.real {x ∈ K | 0 ≤ ⟪e, x⟫} :=
    lt_trans (by norm_num) (hK.one_div_three_lt_halfspace_nonneg hd)
  positivity

/-- Lower bound `1 / 3 < modelRight e K` for a normalized body in dimension `n ≥ 2`. -/
theorem IsNormalizedBody.one_div_three_lt_modelRight {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) :
    (1 : ℝ) / 3 < modelRight e K := by
  rw [modelRight_def]
  have hk0_pos : 0 < sectionVol e K 0 := hK.sectionVol_zero_pos hd
  have hk0_le : sectionVol e K 0 ≤ 1 := hK.sectionVol_le_one 0
  have hn_ge2 : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
  have hmass := hK.one_div_three_lt_halfspace_nonneg hd
  calc (1 : ℝ) / 3 < volume.real {x ∈ K | 0 ≤ ⟪e, x⟫} := hmass
    _ = 1 / 1 * volume.real {x ∈ K | 0 ≤ ⟪e, x⟫} := by ring
    _ ≤ (Module.finrank ℝ E : ℝ) / sectionVol e K 0 * volume.real {x ∈ K | 0 ≤ ⟪e, x⟫} := by
        refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
        rw [div_le_div_iff₀ zero_lt_one hk0_pos]
        nlinarith

/-- Upper bound `modelRight e K ≤ 3 * n ^ 2` for a normalized body in dimension `n ≥ 2`. -/
theorem IsNormalizedBody.modelRight_le_three_mul_finrank_sq {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) :
    modelRight e K ≤ 3 * (Module.finrank ℝ E : ℝ) ^ 2 := by
  rw [modelRight_def]
  have hk0_lb := hK.one_div_three_mul_finrank_le_sectionVol_zero hd
  have hk0_pos : 0 < sectionVol e K 0 := hK.sectionVol_zero_pos hd
  have hn_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr (by omega)
  have hvol_le : volume.real {x ∈ K | 0 ≤ ⟪e, x⟫} ≤ 1 :=
    (hK.halfspace_nonneg_lt_one hd).le
  have hinv : (sectionVol e K 0)⁻¹ ≤ 3 * (Module.finrank ℝ E : ℝ) := by
    rw [← one_div, div_le_iff₀ hk0_pos]
    have h1 := mul_le_mul_of_nonneg_left hk0_lb (by positivity : (0 : ℝ) ≤ 3 * Module.finrank ℝ E)
    have heq : 3 * (Module.finrank ℝ E : ℝ) * (1 / (3 * (Module.finrank ℝ E : ℝ))) = 1 := by
      field_simp [hn_pos.ne']
    linarith
  calc (Module.finrank ℝ E : ℝ) / sectionVol e K 0 * volume.real {x ∈ K | 0 ≤ ⟪e, x⟫}
      ≤ (Module.finrank ℝ E : ℝ) / sectionVol e K 0 * 1 :=
        mul_le_mul_of_nonneg_left hvol_le (div_nonneg hn_pos.le hk0_pos.le)
    _ = (Module.finrank ℝ E : ℝ) * (sectionVol e K 0)⁻¹ := by rw [mul_one, div_eq_mul_inv]
    _ ≤ (Module.finrank ℝ E : ℝ) * (3 * (Module.finrank ℝ E : ℝ)) :=
        mul_le_mul_of_nonneg_left hinv hn_pos.le
    _ = 3 * (Module.finrank ℝ E : ℝ) ^ 2 := by ring

/-- Strict negativity `modelLeft e K < 0` for a normalized body in dimension `n ≥ 2`. -/
theorem IsNormalizedBody.modelLeft_lt_zero {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) :
    modelLeft e K < 0 := by
  rw [modelLeft_def, sub_lt_zero]
  set n := Module.finrank ℝ E
  set b' := modelRight e K
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk0_pos : 0 < sectionVol e K 0 := hK.sectionVol_zero_pos hd
  have hb'_pos : 0 < b' := hK.modelRight_pos hd
  have hlt1 : volume.real {x ∈ K | 0 ≤ ⟪e, x⟫} < 1 := hK.halfspace_nonneg_lt_one hd
  have hlt_b' : b' < (n : ℝ) / sectionVol e K 0 := by
    change modelRight e K < (n : ℝ) / sectionVol e K 0
    rw [modelRight_def]
    exact mul_lt_of_lt_one_right (div_pos hn_pos hk0_pos) hlt1
  have hpow_lt : b' ^ n < (n : ℝ) * b' ^ (n - 1) / sectionVol e K 0 := by
    have hbm1 : 0 < b' ^ (n - 1) := pow_pos hb'_pos _
    have hsplit : b' ^ n = b' * b' ^ (n - 1) := by
      have hn1 : n = (n - 1) + 1 := by omega
      nth_rw 1 [hn1, pow_succ']
    rw [hsplit]
    calc b' * b' ^ (n - 1) < ((n : ℝ) / sectionVol e K 0) * b' ^ (n - 1) :=
          mul_lt_mul_of_pos_right hlt_b' hbm1
      _ = (n : ℝ) * b' ^ (n - 1) / sectionVol e K 0 := by ring
  have hroot :=
    Real.rpow_lt_rpow (pow_nonneg hb'_pos.le n) hpow_lt (by positivity : (0 : ℝ) < 1 / n)
  rw [← Real.rpow_natCast b' n, ← Real.rpow_mul hb'_pos.le,
    mul_one_div_cancel hn_pos.ne', Real.rpow_one] at hroot
  exact hroot

/-- Strict interval non-degeneracy `modelLeft e K < modelRight e K`. -/
theorem IsNormalizedBody.modelLeft_lt_modelRight {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) :
    modelLeft e K < modelRight e K :=
  (hK.modelLeft_lt_zero hd).trans (hK.modelRight_pos hd)

/-- At `x = 0`, `modelRad e K 0 = sectionRad e K 0`. -/
theorem IsNormalizedBody.modelRad_zero {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) :
    modelRad e K 0 = sectionRad e K 0 := by
  have hmem : (0 : ℝ) ∈ Icc (modelLeft e K) (modelRight e K) :=
    ⟨(hK.modelLeft_lt_zero hd).le, (hK.modelRight_pos hd).le⟩
  rw [modelRad_of_mem hmem, sub_zero, mul_div_cancel_right₀ _ (hK.modelRight_pos hd).ne']

/-- Integrability of `x ↦ modelRad e K x ^ (n - 1)` on `ℝ`. -/
theorem integrable_modelRad_pow (e : E) (K : Set E) (hd : 2 ≤ Module.finrank ℝ E) :
    Integrable (fun x ↦ modelRad e K x ^ (Module.finrank ℝ E - 1)) := by
  set n := Module.finrank ℝ E
  have heq : (fun x ↦ modelRad e K x ^ (n - 1)) = (Icc (modelLeft e K) (modelRight e K)).indicator
      (fun x ↦ (sectionRad e K 0 * (modelRight e K - x) / modelRight e K) ^ (n - 1)) := by
    ext x
    by_cases hx : x ∈ Icc (modelLeft e K) (modelRight e K)
    · simp [hx]
    · simp [hx, zero_pow (by omega : n - 1 ≠ 0)]
  rw [heq, integrable_indicator_iff measurableSet_Icc]
  exact (Continuous.pow (by fun_prop) (n - 1)).continuousOn.integrableOn_Icc

/-- Integrability of `x ↦ x * modelRad e K x ^ (n - 1)` on `ℝ`. -/
theorem integrable_mul_modelRad_pow (e : E) (K : Set E) (hd : 2 ≤ Module.finrank ℝ E) :
    Integrable (fun x ↦ x * modelRad e K x ^ (Module.finrank ℝ E - 1)) := by
  set n := Module.finrank ℝ E
  have heq : (fun x ↦ x * modelRad e K x ^ (n - 1)) =
      (Icc (modelLeft e K) (modelRight e K)).indicator
        (fun x ↦ x * (sectionRad e K 0 * (modelRight e K - x) / modelRight e K) ^ (n - 1)) := by
    ext x
    by_cases hx : x ∈ Icc (modelLeft e K) (modelRight e K)
    · simp [hx]
    · simp [hx, zero_pow (by omega : n - 1 ≠ 0)]
  rw [heq, integrable_indicator_iff measurableSet_Icc]
  exact (continuous_id.mul (Continuous.pow (by fun_prop) (n - 1))).continuousOn.integrableOn_Icc

/-- Integral of `modelRad e K x ^ (n - 1)` over any right subinterval `[u, modelRight e K]` inside
`[modelLeft e K, modelRight e K]`. -/
theorem IsNormalizedBody.setIntegral_Icc_modelRad_pow {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) {u : ℝ}
    (hau : modelLeft e K ≤ u) (hub : u ≤ modelRight e K) :
    ∫ x in Icc u (modelRight e K), modelRad e K x ^ (Module.finrank ℝ E - 1) =
      sectionVol e K 0 * modelRight e K / (Module.finrank ℝ E : ℝ) *
        (1 - u / modelRight e K) ^ Module.finrank ℝ E := by
  have hb' : 0 < modelRight e K := hK.modelRight_pos hd
  have hcongr : ∫ x in Icc u (modelRight e K), modelRad e K x ^ (Module.finrank ℝ E - 1) =
      ∫ x in Icc u (modelRight e K),
        (sectionRad e K 0 * (1 - x / modelRight e K)) ^ (Module.finrank ℝ E - 1) := by
    refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
    rw [modelRad_of_mem ⟨hau.trans hx.1, hx.2⟩]
    congr 1
    field_simp [hb'.ne']
  rw [hcongr, integral_one_sub_div_pow_right hb' hub, sectionRad_pow_eq hd K 0,
    Nat.sub_add_cancel (by omega : 1 ≤ Module.finrank ℝ E),
    Nat.cast_sub (by omega : 1 ≤ Module.finrank ℝ E), Nat.cast_one, sub_add_cancel]

/-- Right halfline integral of `modelRad e K x ^ (n - 1)`:
`∫ x in Icc 0 (modelRight e K), modelRad e K x ^ (n - 1) = volume.real {x ∈ K | 0 ≤ ⟪e, x⟫}`. -/
theorem IsNormalizedBody.setIntegral_Icc_zero_modelRight_modelRad_pow {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) :
    ∫ x in Icc (0 : ℝ) (modelRight e K), modelRad e K x ^ (Module.finrank ℝ E - 1) =
      volume.real {x ∈ K | 0 ≤ ⟪e, x⟫} := by
  rw [hK.setIntegral_Icc_modelRad_pow hd (hK.modelLeft_lt_zero hd).le
      (hK.modelRight_pos hd).le,
    zero_div, sub_zero, one_pow, mul_one, modelRight_def]
  have hk0_ne : sectionVol e K 0 ≠ 0 := (hK.sectionVol_zero_pos hd).ne'
  have hn_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hk0_ne, hn_ne]

/-- Total support integral of `modelRad e K x ^ (n - 1)`:
`∫ x in Icc (modelLeft e K) (modelRight e K), modelRad e K x ^ (n - 1) = 1`. -/
theorem IsNormalizedBody.setIntegral_Icc_modelLeft_modelRight_modelRad_pow {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) :
    ∫ x in Icc (modelLeft e K) (modelRight e K), modelRad e K x ^ (Module.finrank ℝ E - 1) = 1 := by
  set n := Module.finrank ℝ E
  have ha' : modelLeft e K < 0 := hK.modelLeft_lt_zero hd
  have hb' : 0 < modelRight e K := hK.modelRight_pos hd
  have hk0_pos : 0 < sectionVol e K 0 := hK.sectionVol_zero_pos hd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [hK.setIntegral_Icc_modelRad_pow hd le_rfl (ha'.trans hb').le]
  have hdiff : modelRight e K - modelLeft e K =
      ((n : ℝ) * modelRight e K ^ (n - 1) / sectionVol e K 0) ^ (1 / (n : ℝ)) := by
    rw [modelLeft_def, sub_sub_cancel]
  have hsub : 1 - modelLeft e K / modelRight e K =
      (modelRight e K - modelLeft e K) / modelRight e K := by
    field_simp [hb'.ne']
  have hpow_diff : (modelRight e K - modelLeft e K) ^ n =
      (n : ℝ) * modelRight e K ^ (n - 1) / sectionVol e K 0 := by
    rw [hdiff, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hn_pos.ne', Real.rpow_one]
  have hpow_ratio : (1 - modelLeft e K / modelRight e K) ^ n =
      (n : ℝ) / (modelRight e K * sectionVol e K 0) := by
    rw [hsub, div_pow, hpow_diff]
    have hbn : modelRight e K ^ n = modelRight e K * modelRight e K ^ (n - 1) := by
      have hn1 : n = (n - 1) + 1 := by omega
      nth_rw 1 [hn1, pow_succ']
    rw [hbn]
    have hbm1_ne : modelRight e K ^ (n - 1) ≠ 0 := pow_ne_zero _ hb'.ne'
    field_simp [hk0_pos.ne', hb'.ne', hbm1_ne]
  rw [hpow_ratio]
  dsimp only [n]
  field_simp [hk0_pos.ne', hb'.ne', show (Module.finrank ℝ E : ℝ) ≠ 0 from by positivity]

/-- Left halfline integral of `modelRad e K x ^ (n - 1)`:
`∫ x in Icc (modelLeft e K) 0, modelRad e K x ^ (n - 1) = volume.real {x ∈ K | ⟪e, x⟫ ≤ 0}`. -/
theorem IsNormalizedBody.setIntegral_Icc_modelLeft_zero_modelRad_pow {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) :
    ∫ x in Icc (modelLeft e K) (0 : ℝ), modelRad e K x ^ (Module.finrank ℝ E - 1) =
      volume.real {x ∈ K | ⟪e, x⟫ ≤ 0} := by
  have ha' : modelLeft e K < 0 := hK.modelLeft_lt_zero hd
  have hb' : 0 < modelRight e K := hK.modelRight_pos hd
  have hint := integrable_modelRad_pow e K hd
  have hsplit : (∫ x in Icc (modelLeft e K) (0 : ℝ), modelRad e K x ^ (Module.finrank ℝ E - 1)) +
      (∫ x in Icc (0 : ℝ) (modelRight e K), modelRad e K x ^ (Module.finrank ℝ E - 1)) =
      ∫ x in Icc (modelLeft e K) (modelRight e K), modelRad e K x ^ (Module.finrank ℝ E - 1) := by
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ha'.le, ← intervalIntegral.integral_of_le hb'.le,
      ← intervalIntegral.integral_of_le (ha'.trans hb').le]
    exact intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha'.le).mpr
        (hint.integrableOn.mono_set Ioc_subset_Icc_self))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb'.le).mpr
        (hint.integrableOn.mono_set Ioc_subset_Icc_self))
  rw [hK.setIntegral_Icc_zero_modelRight_modelRad_pow hd,
    hK.setIntegral_Icc_modelLeft_modelRight_modelRad_pow hd] at hsplit
  linarith [hK.volumeReal_halfspace_add_halfspace_eq_one]

/-- Total integral `∫ x, modelRad e K x ^ (n - 1) = 1`. -/
theorem IsNormalizedBody.integral_modelRad_pow {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) :
    ∫ x, modelRad e K x ^ (Module.finrank ℝ E - 1) = 1 := by
  have heq : (fun x ↦ modelRad e K x ^ (Module.finrank ℝ E - 1)) =
      (Icc (modelLeft e K) (modelRight e K)).indicator
        (fun x ↦ modelRad e K x ^ (Module.finrank ℝ E - 1)) := by
    ext x
    by_cases hx : x ∈ Icc (modelLeft e K) (modelRight e K)
    · simp [hx]
    · simp [hx, zero_pow (by omega : Module.finrank ℝ E - 1 ≠ 0)]
  rw [heq, integral_indicator measurableSet_Icc]
  exact hK.setIntegral_Icc_modelLeft_modelRight_modelRad_pow hd

/-- Global bound `modelRad e K x ^ (n - 1) ≤ 3 * n` for all `x : ℝ`. -/
theorem IsNormalizedBody.modelRad_pow_le_three_mul_finrank {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) (x : ℝ) :
    modelRad e K x ^ (Module.finrank ℝ E - 1) ≤ 3 * (Module.finrank ℝ E : ℝ) := by
  set n := Module.finrank ℝ E
  set a' := modelLeft e K
  set b' := modelRight e K
  have ha' : a' < 0 := hK.modelLeft_lt_zero hd
  have hb' : 0 < b' := hK.modelRight_pos hd
  have hwidth : (1 : ℝ) / 3 < b' - a' := by linarith [hK.one_div_three_lt_modelRight hd]
  have hk0_pos : 0 < sectionVol e K 0 := hK.sectionVol_zero_pos hd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hdiff : b' - a' = ((n : ℝ) * b' ^ (n - 1) / sectionVol e K 0) ^ (1 / (n : ℝ)) := by
    dsimp only [a', b', n]
    rw [modelLeft_def, sub_sub_cancel]
  have hpow_diff : (b' - a') ^ n = (n : ℝ) * b' ^ (n - 1) / sectionVol e K 0 := by
    rw [hdiff, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hn_pos.ne', Real.rpow_one]
  have hca' : modelRad e K a' ^ (n - 1) * (b' - a') = n := by
    rw [modelRad_of_mem (left_mem_Icc.mpr (ha'.trans hb').le), div_pow, mul_pow,
      sectionRad_pow_eq hd K 0]
    have hsplit : (b' - a') ^ (n - 1) * (b' - a') = (b' - a') ^ n := by
      have hn1 : n - 1 + 1 = n := by omega
      rw [← pow_succ, hn1]
    change sectionVol e K 0 * (b' - a') ^ (n - 1) / b' ^ (n - 1) * (b' - a') = (n : ℝ)
    calc sectionVol e K 0 * (b' - a') ^ (n - 1) / b' ^ (n - 1) * (b' - a')
        = sectionVol e K 0 * ((b' - a') ^ (n - 1) * (b' - a')) / b' ^ (n - 1) := by ring
      _ = sectionVol e K 0 * (b' - a') ^ n / b' ^ (n - 1) := by rw [hsplit]
      _ = sectionVol e K 0 * ((n : ℝ) * b' ^ (n - 1) / sectionVol e K 0) / b' ^ (n - 1) := by
          rw [hpow_diff]
      _ = (n : ℝ) := by
          have hbm1 : b' ^ (n - 1) ≠ 0 := pow_ne_zero _ hb'.ne'
          field_simp [hk0_pos.ne', hbm1]
  have hca'_le : modelRad e K a' ^ (n - 1) ≤ 3 * (n : ℝ) := by
    have hpow_pos : 0 < modelRad e K a' ^ (n - 1) := by
      rw [modelRad_of_mem (left_mem_Icc.mpr (ha'.trans hb').le)]
      exact pow_pos (div_pos (mul_pos (hK.sectionRad_zero_pos hd)
        (sub_pos.mpr (hK.modelLeft_lt_modelRight hd))) (hK.modelRight_pos hd)) _
    nlinarith
  by_cases hx : x ∈ Icc a' b'
  · have hmono : modelRad e K x ≤ modelRad e K a' := by
      rw [modelRad_of_mem hx, modelRad_of_mem (left_mem_Icc.mpr (ha'.trans hb').le)]
      refine div_le_div_of_nonneg_right ?_ (hK.modelRight_pos hd).le
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left hx.1 _) (sectionRad_nonneg e K 0)
    exact (pow_le_pow_left₀ (modelRad_nonneg e K x) hmono (n - 1)).trans hca'_le
  · rw [modelRad_of_notMem hx, zero_pow (by omega : n - 1 ≠ 0)]
    positivity

end ComparisonProfile

/-! ### 3. Endpoint ordering and crossing properties (`\ref{aborder}`) -/

section OrderAndCrossing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Endpoint comparison `supportMax e K ≤ modelRight e K`. -/
theorem IsNormalizedBody.supportMax_le_modelRight {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) :
    supportMax e K ≤ modelRight e K := by
  set a := supportMin e K
  set b := supportMax e K
  set a' := modelLeft e K
  set b' := modelRight e K
  set n := Module.finrank ℝ E
  by_contra hlt
  push Not at hlt
  have ha' : a' < 0 := hK.modelLeft_lt_zero hd
  have hb' : 0 < b' := hK.modelRight_pos hd
  have hconc := concaveOn_sectionRad hK.convex hK.isCompact hK.norm_eq_one
  have hb'_mem : b' ∈ Icc a b := ⟨hK.supportMin_lt_zero.le.trans hb'.le, hlt.le⟩
  have hgb'_pos : 0 < sectionRad e K b' := by
    have h0_mem : (0 : ℝ) ∈ Icc a b := ⟨hK.supportMin_lt_zero.le, hK.zero_lt_supportMax.le⟩
    have hb_mem : b ∈ Icc a b := right_mem_Icc.mpr hK.supportMin_lt_supportMax.le
    have hα : 0 < 1 - b' / b := sub_pos.mpr ((div_lt_one hK.zero_lt_supportMax).mpr hlt)
    have hβ : 0 ≤ b' / b := div_nonneg hb'.le hK.zero_lt_supportMax.le
    have hcomb : (1 - b' / b) • (0 : ℝ) + (b' / b) • b = b' := by
      simp only [smul_eq_mul, mul_zero, zero_add]
      have hb_ne : b ≠ 0 := hK.zero_lt_supportMax.ne'
      field_simp [hb_ne]
    have hc := hconc.2 h0_mem hb_mem hα.le hβ (sub_add_cancel 1 (b' / b))
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hc
    have h1 : 0 < (1 - b' / b) * sectionRad e K 0 := mul_pos hα (hK.sectionRad_zero_pos hd)
    have h2 : 0 ≤ (b' / b) * sectionRad e K b := mul_nonneg hβ (sectionRad_nonneg e K b)
    linarith
  have hlt_on : ∀ x ∈ Ioc 0 b', modelRad e K x < sectionRad e K x := by
    intro x hx
    have h0_mem : (0 : ℝ) ∈ Icc a b := ⟨hK.supportMin_lt_zero.le, hK.zero_lt_supportMax.le⟩
    have ht0 : 0 < x / b' := div_pos hx.1 hb'
    have ht1 : x / b' ≤ 1 := (div_le_one hb').mpr hx.2
    have hα : 0 ≤ 1 - x / b' := sub_nonneg.mpr ht1
    have hcomb : (1 - x / b') • (0 : ℝ) + (x / b') • b' = x := by
      simp only [smul_eq_mul, mul_zero, zero_add]
      field_simp [hb'.ne']
    have hc := hconc.2 h0_mem hb'_mem hα ht0.le (sub_add_cancel 1 (x / b'))
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hc
    have hcx : modelRad e K x = (1 - x / b') * sectionRad e K 0 := by
      rw [modelRad_of_mem ⟨ha'.le.trans hx.1.le, hx.2⟩]
      change sectionRad e K 0 * (b' - x) / b' = (1 - x / b') * sectionRad e K 0
      field_simp [hb'.ne']
    have hstrict : (1 - x / b') * sectionRad e K 0 <
        (1 - x / b') * sectionRad e K 0 + (x / b') * sectionRad e K b' :=
      lt_add_of_pos_right _ (mul_pos ht0 hgb'_pos)
    linarith
  have hvol_lt : ∀ x ∈ Ioo 0 b', modelRad e K x ^ (n - 1) < sectionVol e K x := fun x hx ↦ by
    rw [← sectionRad_pow_eq hd K x]
    exact pow_lt_pow_left₀ (hlt_on x ⟨hx.1, hx.2.le⟩) (modelRad_nonneg e K x) (by omega)
  have hint_c : ∫ x in Ioo 0 b', modelRad e K x ^ (n - 1) = volume.real {x ∈ K | 0 ≤ ⟪e, x⟫} := by
    rw [← integral_Icc_eq_integral_Ioo]
    exact hK.setIntegral_Icc_zero_modelRight_modelRad_pow hd
  have hcont_c : ContinuousOn (fun x ↦ modelRad e K x ^ (n - 1)) (Icc 0 b') := by
    have hcont : Continuous (fun x : ℝ ↦ (sectionRad e K 0 * (b' - x) / b') ^ (n - 1)) := by
      fun_prop
    exact hcont.continuousOn.congr fun x hx ↦ by
      rw [modelRad_of_mem ⟨ha'.le.trans hx.1, hx.2⟩]
  have hcont_g : ContinuousOn (sectionVol e K) (Icc 0 b') :=
    (continuousOn_sectionVol hK.convex hK.isCompact hK.norm_eq_one).mono
      (Icc_subset_Icc hK.supportMin_lt_zero.le hlt.le)
  have hpos_diff : 0 < ∫ x in Ioo 0 b', (sectionVol e K x - modelRad e K x ^ (n - 1)) := by
    have hint_diff : IntegrableOn (fun x ↦ sectionVol e K x - modelRad e K x ^ (n - 1))
        (Ioo 0 b') :=
      (hcont_g.integrableOn_Icc.sub hcont_c.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ sub_nonneg.mpr (hvol_lt x hx).le)
      hint_diff]
    have hmeas_pos : 0 < volume (Ioo 0 b') := by simp [Real.volume_Ioo, hb']
    refine hmeas_pos.trans_le (measure_mono fun x hx ↦ ⟨(sub_pos.mpr (hvol_lt x hx)).ne', hx⟩)
  rw [integral_sub (hcont_g.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (hcont_c.integrableOn_Icc.mono_set Ioo_subset_Icc_self), hint_c] at hpos_diff
  have hle_b : ∫ x in Ioo 0 b', sectionVol e K x ≤ ∫ x in Icc 0 b, sectionVol e K x := by
    rw [← integral_Icc_eq_integral_Ioo]
    exact setIntegral_mono_set (integrable_sectionVol hK.isCompact hK.norm_eq_one).integrableOn
      (ae_of_all _ fun x ↦ sectionVol_nonneg e K x)
      (ae_of_all _ fun x hx ↦ ⟨hx.1, hx.2.trans hlt.le⟩)
  rw [← hK.volumeReal_halfspace_nonneg_eq] at hle_b
  linarith

/-- Existence of some height `β ∈ (0, supportMax e K]` where `modelRad e K β ≤ sectionRad e K β`.
-/
theorem IsNormalizedBody.exists_mem_Ioc_modelRad_le_sectionRad {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) :
    ∃ β ∈ Ioc 0 (supportMax e K), modelRad e K β ≤ sectionRad e K β := by
  set b := supportMax e K
  set a' := modelLeft e K
  set b' := modelRight e K
  set n := Module.finrank ℝ E
  by_contra hnone
  push Not at hnone
  have ha' : a' < 0 := hK.modelLeft_lt_zero hd
  have hb : 0 < b := hK.zero_lt_supportMax
  have hb_le : b ≤ b' := hK.supportMax_le_modelRight hd
  have hvol_lt : ∀ x ∈ Ioo 0 b, sectionVol e K x < modelRad e K x ^ (n - 1) := fun x hx ↦ by
    rw [← sectionRad_pow_eq hd K x]
    exact pow_lt_pow_left₀ (hnone x ⟨hx.1, hx.2.le⟩) (sectionRad_nonneg e K x) (by omega)
  have hcont_c : ContinuousOn (fun x ↦ modelRad e K x ^ (n - 1)) (Icc 0 b) := by
    have hcont : Continuous (fun x : ℝ ↦ (sectionRad e K 0 * (b' - x) / b') ^ (n - 1)) := by
      fun_prop
    exact hcont.continuousOn.congr fun x hx ↦ by
      rw [modelRad_of_mem ⟨ha'.le.trans hx.1, hx.2.trans hb_le⟩]
  have hcont_g : ContinuousOn (sectionVol e K) (Icc 0 b) :=
    (continuousOn_sectionVol hK.convex hK.isCompact hK.norm_eq_one).mono
      (Icc_subset_Icc hK.supportMin_lt_zero.le le_rfl)
  have hpos_diff : 0 < ∫ x in Ioo 0 b, (modelRad e K x ^ (n - 1) - sectionVol e K x) := by
    have hint_diff : IntegrableOn (fun x ↦ modelRad e K x ^ (n - 1) - sectionVol e K x)
        (Ioo 0 b) :=
      (hcont_c.integrableOn_Icc.sub hcont_g.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ sub_nonneg.mpr (hvol_lt x hx).le)
      hint_diff]
    have hmeas_pos : 0 < volume (Ioo 0 b) := by simp [Real.volume_Ioo, hb]
    refine hmeas_pos.trans_le (measure_mono fun x hx ↦ ⟨(sub_pos.mpr (hvol_lt x hx)).ne', hx⟩)
  rw [integral_sub (hcont_c.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (hcont_g.integrableOn_Icc.mono_set Ioo_subset_Icc_self),
    ← integral_Icc_eq_integral_Ioo, ← integral_Icc_eq_integral_Ioo,
    ← hK.volumeReal_halfspace_nonneg_eq] at hpos_diff
  have hc_mono : ∫ x in Icc 0 b, modelRad e K x ^ (n - 1) ≤
      ∫ x in Icc 0 b', modelRad e K x ^ (n - 1) :=
    setIntegral_mono_set (integrable_modelRad_pow e K hd).integrableOn
      (ae_of_all _ fun x ↦ pow_nonneg (modelRad_nonneg e K x) (n - 1))
      (ae_of_all _ fun x hx ↦ ⟨hx.1, hx.2.trans hb_le⟩)
  rw [hK.setIntegral_Icc_zero_modelRight_modelRad_pow hd] at hc_mono
  linarith

private lemma sectionRad_le_linear_left_of_right_ge {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K)
    {β : ℝ} (hβ_mem : β ∈ Ioc 0 (supportMax e K))
    (hβ_ge : modelRad e K β ≤ sectionRad e K β)
    {z : ℝ} (hz_ab : z ∈ Icc (supportMin e K) 0) (hz_ab' : z ∈ Icc (modelLeft e K) 0) :
    sectionRad e K z ≤ modelRad e K z := by
  set a := supportMin e K
  set b := supportMax e K
  set a' := modelLeft e K
  set b' := modelRight e K
  rcases eq_or_lt_of_le hz_ab.2 with rfl | hz_neg
  · rw [hK.modelRad_zero hd]
  · by_contra hgt
    push Not at hgt
    have hb_le : b ≤ b' := hK.supportMax_le_modelRight hd
    have hb' : 0 < b' := hK.modelRight_pos hd
    have hβ_ab : β ∈ Icc a b := ⟨hK.supportMin_lt_zero.le.trans hβ_mem.1.le, hβ_mem.2⟩
    have hz_in_ab : z ∈ Icc a b := ⟨hz_ab.1, hz_ab.2.trans hK.zero_lt_supportMax.le⟩
    have hden : 0 < β - z := by linarith [hβ_mem.1]
    have hα : 0 ≤ β / (β - z) := div_nonneg hβ_mem.1.le hden.le
    have hγ : 0 ≤ (-z) / (β - z) := div_nonneg (by linarith) hden.le
    have hsum : β / (β - z) + (-z) / (β - z) = 1 := by
      rw [← add_div, ← sub_eq_add_neg, div_self hden.ne']
    have hcomb : (β / (β - z)) • z + ((-z) / (β - z)) • β = 0 := by
      simp only [smul_eq_mul]
      field_simp [hden.ne']
      ring
    have hconc := (concaveOn_sectionRad hK.convex hK.isCompact hK.norm_eq_one).2
      hz_in_ab hβ_ab hα hγ hsum
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hconc
    have hlin_c : β / (β - z) * modelRad e K z + (-z) / (β - z) * modelRad e K β =
        modelRad e K 0 := by
      have hcz : modelRad e K z = sectionRad e K 0 * (b' - z) / b' :=
        modelRad_of_mem ⟨hz_ab'.1, hz_ab'.2.trans hb'.le⟩
      have hcβ : modelRad e K β = sectionRad e K 0 * (b' - β) / b' :=
        modelRad_of_mem ⟨(hK.modelLeft_lt_zero hd).le.trans hβ_mem.1.le, hβ_mem.2.trans hb_le⟩
      rw [hcz, hcβ, hK.modelRad_zero hd]
      field_simp [hden.ne', hb'.ne']
      ring
    have hstrict1 : β / (β - z) * modelRad e K z < β / (β - z) * sectionRad e K z :=
      mul_lt_mul_of_pos_left hgt (div_pos hβ_mem.1 hden)
    have hle2 : (-z) / (β - z) * modelRad e K β ≤ (-z) / (β - z) * sectionRad e K β :=
      mul_le_mul_of_nonneg_left hβ_ge hγ
    have h0_eq : modelRad e K 0 = sectionRad e K 0 := hK.modelRad_zero hd
    linarith

/-- Endpoint comparison `supportMin e K ≤ modelLeft e K`. -/
theorem IsNormalizedBody.supportMin_le_modelLeft {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) :
    supportMin e K ≤ modelLeft e K := by
  set a := supportMin e K
  set b := supportMax e K
  set a' := modelLeft e K
  set b' := modelRight e K
  set n := Module.finrank ℝ E
  by_contra hlt
  push Not at hlt
  obtain ⟨β, hβ_mem, hβ_ge⟩ := hK.exists_mem_Ioc_modelRad_le_sectionRad hd
  have ha' : a' < 0 := hK.modelLeft_lt_zero hd
  have ha : a < 0 := hK.supportMin_lt_zero
  have hb' : 0 < b' := hK.modelRight_pos hd
  have hle_left : ∀ x ∈ Icc a 0, sectionRad e K x ≤ modelRad e K x := fun x hx ↦
    sectionRad_le_linear_left_of_right_ge hd hK hβ_mem hβ_ge hx ⟨hlt.le.trans hx.1, hx.2⟩
  have hvol_le : ∀ x ∈ Icc a 0, sectionVol e K x ≤ modelRad e K x ^ (n - 1) := fun x hx ↦ by
    rw [← sectionRad_pow_eq hd K x]
    exact pow_le_pow_left₀ (sectionRad_nonneg e K x) (hle_left x hx) (n - 1)
  have hint_le : ∫ x in Icc a (0 : ℝ), sectionVol e K x ≤
      ∫ x in Icc a (0 : ℝ), modelRad e K x ^ (n - 1) :=
    setIntegral_mono_on (integrable_sectionVol hK.isCompact hK.norm_eq_one).integrableOn
      ((integrable_modelRad_pow e K hd).integrableOn) measurableSet_Icc hvol_le
  have hdiff_pos : 0 < ∫ x in Icc a' a, modelRad e K x ^ (n - 1) := by
    have hcont_c : ContinuousOn (fun x ↦ modelRad e K x ^ (n - 1)) (Icc a' a) := by
      have hcont : Continuous (fun x : ℝ ↦ (sectionRad e K 0 * (b' - x) / b') ^ (n - 1)) := by
        fun_prop
      exact hcont.continuousOn.congr fun x hx ↦ by
        rw [modelRad_of_mem ⟨hx.1, hx.2.trans (ha.le.trans hb'.le)⟩]
    rw [integral_Icc_eq_integral_Ioo, setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x _ ↦ pow_nonneg (modelRad_nonneg e K x) _)
      (hcont_c.integrableOn_Icc.mono_set Ioo_subset_Icc_self)]
    have hpos_val : ∀ x ∈ Ioo a' a, 0 < modelRad e K x ^ (n - 1) := fun x hx ↦ by
      have hx_mem : x ∈ Icc a' b' := ⟨hx.1.le, (hx.2.trans ha).le.trans hb'.le⟩
      have hcx_pos : 0 < modelRad e K x := by
        rw [modelRad_of_mem hx_mem]
        exact div_pos (mul_pos (hK.sectionRad_zero_pos hd) (by linarith [hx.2, ha])) hb'
      exact pow_pos hcx_pos (n - 1)
    have hmeas_pos : 0 < volume (Ioo a' a) := by simp [Real.volume_Ioo, hlt]
    exact hmeas_pos.trans_le (measure_mono fun x hx ↦ ⟨(hpos_val x hx).ne', hx⟩)
  have hsplit : (∫ x in Icc a' a, modelRad e K x ^ (n - 1)) +
      (∫ x in Icc a (0 : ℝ), modelRad e K x ^ (n - 1)) =
      ∫ x in Icc a' (0 : ℝ), modelRad e K x ^ (n - 1) := by
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hlt.le, ← intervalIntegral.integral_of_le ha.le,
      ← intervalIntegral.integral_of_le ha'.le]
    exact intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le).mpr
        ((integrable_modelRad_pow e K hd).integrableOn.mono_set Ioc_subset_Icc_self))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mpr
        ((integrable_modelRad_pow e K hd).integrableOn.mono_set Ioc_subset_Icc_self))
  rw [← hK.volumeReal_halfspace_nonpos_eq] at hint_le
  rw [hK.setIntegral_Icc_modelLeft_zero_modelRad_pow hd] at hsplit
  linarith

/-- On `[modelLeft e K, 0]`, `sectionRad e K x ≤ modelRad e K x`. -/
theorem IsNormalizedBody.sectionRad_le_modelRad_of_mem_left {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K)
    {x : ℝ} (hx : x ∈ Icc (modelLeft e K) (0 : ℝ)) :
    sectionRad e K x ≤ modelRad e K x := by
  obtain ⟨β, hβ_mem, hβ_ge⟩ := hK.exists_mem_Ioc_modelRad_le_sectionRad hd
  exact sectionRad_le_linear_left_of_right_ge hd hK hβ_mem hβ_ge
    ⟨(hK.supportMin_le_modelLeft hd).trans hx.1, hx.2⟩ hx

/-- Sharp single-crossing property on `[0, supportMax e K]`: there exists
`v ∈ (0, supportMax e K]` such that `modelRad e K ≤ sectionRad e K` on `[0, v]` and
`sectionRad e K ≤ modelRad e K` on `(v, supportMax e K]`. -/
theorem IsNormalizedBody.exists_crossing_sectionRad_modelRad {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) :
    ∃ v ∈ Ioc 0 (supportMax e K),
      (∀ x ∈ Icc 0 v, modelRad e K x ≤ sectionRad e K x) ∧
      (∀ x ∈ Ioc v (supportMax e K), sectionRad e K x ≤ modelRad e K x) := by
  set a := supportMin e K
  set b := supportMax e K
  set a' := modelLeft e K
  set b' := modelRight e K
  obtain ⟨β, hβ_mem, hβ_ge⟩ := hK.exists_mem_Ioc_modelRad_le_sectionRad hd
  have ha : a < 0 := hK.supportMin_lt_zero
  have ha' : a' < 0 := hK.modelLeft_lt_zero hd
  have hb : 0 < b := hK.zero_lt_supportMax
  have hb_le : b ≤ b' := hK.supportMax_le_modelRight hd
  have hb' : 0 < b' := hK.modelRight_pos hd
  let S : Set ℝ := {x ∈ Icc 0 b | modelRad e K x ≤ sectionRad e K x}
  have hS_ne : S.Nonempty := ⟨β, ⟨hβ_mem.1.le, hβ_mem.2⟩, hβ_ge⟩
  have hS_bdd : BddAbove S := ⟨b, fun _ hx ↦ hx.1.2⟩
  set v := sSup S
  have hv_mem : v ∈ Ioc 0 b :=
    ⟨lt_of_lt_of_le hβ_mem.1 (le_csSup hS_bdd ⟨⟨hβ_mem.1.le, hβ_mem.2⟩, hβ_ge⟩),
     csSup_le hS_ne fun _ hx ↦ hx.1.2⟩
  have hv_ge : modelRad e K v ≤ sectionRad e K v := by
    let f : ℝ → ℝ := fun x ↦ sectionRad e K x - modelRad e K x
    have hcont_g : ContinuousOn (sectionRad e K) (Icc 0 b) :=
      (continuousOn_sectionRad hd hK.convex hK.isCompact hK.norm_eq_one).mono
        (Icc_subset_Icc ha.le le_rfl)
    have hcont_c : ContinuousOn (modelRad e K) (Icc 0 b) := by
      have hcont : Continuous (fun x : ℝ ↦ sectionRad e K 0 * (b' - x) / b') := by fun_prop
      exact hcont.continuousOn.congr fun x hx ↦
        modelRad_of_mem ⟨ha'.le.trans hx.1, hx.2.trans hb_le⟩
    have hS_eq : S = Icc 0 b ∩ f ⁻¹' Ici 0 := by
      ext x
      simp only [S, mem_inter_iff, mem_preimage, mem_Ici, mem_ofPred_eq, f, sub_nonneg]
    have hS_closed : IsClosed S := by
      rw [hS_eq]
      exact (hcont_g.sub hcont_c).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    exact (hS_closed.csSup_mem hS_ne hS_bdd).2
  refine ⟨v, hv_mem, ?_, ?_⟩
  · intro x hx
    have hv_pos : 0 < v := hv_mem.1
    have hα : 0 ≤ 1 - x / v := sub_nonneg.mpr ((div_le_one hv_pos).mpr hx.2)
    have hγ : 0 ≤ x / v := div_nonneg hx.1 hv_pos.le
    have hsum : (1 - x / v) + x / v = 1 := sub_add_cancel 1 (x / v)
    have h0_ab : (0 : ℝ) ∈ Icc a b := ⟨ha.le, hb.le⟩
    have hv_ab : v ∈ Icc a b := ⟨ha.le.trans hv_pos.le, hv_mem.2⟩
    have hcomb : (1 - x / v) • (0 : ℝ) + (x / v) • v = x := by
      simp only [smul_eq_mul, mul_zero, zero_add]
      field_simp [hv_pos.ne']
    have hconc := (concaveOn_sectionRad hK.convex hK.isCompact hK.norm_eq_one).2
      h0_ab hv_ab hα hγ hsum
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hconc
    have hlin_c : modelRad e K x =
        (1 - x / v) * modelRad e K 0 + (x / v) * modelRad e K v := by
      have hx_mem : x ∈ Icc a' b' :=
        ⟨ha'.le.trans hx.1, hx.2.trans (hv_mem.2.trans hb_le)⟩
      have hv_mem' : v ∈ Icc a' b' :=
        ⟨ha'.le.trans hv_pos.le, hv_mem.2.trans hb_le⟩
      rw [modelRad_of_mem hx_mem, hK.modelRad_zero hd, modelRad_of_mem hv_mem']
      field_simp [hv_pos.ne', (hK.modelRight_pos hd).ne']
      ring
    have hlin_le : (1 - x / v) * modelRad e K 0 + (x / v) * modelRad e K v ≤
        (1 - x / v) * sectionRad e K 0 + (x / v) * sectionRad e K v := by
      rw [hK.modelRad_zero hd]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hv_ge hγ)
    linarith
  · intro x hx
    have hnot : x ∉ S := fun hm ↦ (not_le_of_gt hx.1) (le_csSup hS_bdd hm)
    by_contra hlt
    push Not at hlt
    exact hnot ⟨⟨hv_mem.1.le.trans hx.1.le, hx.2⟩, hlt.le⟩

/-- Above `supportMax e K`, `sectionRad e K x = 0 ≤ modelRad e K x`. -/
theorem IsNormalizedBody.sectionRad_le_modelRad_of_gt {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) {x : ℝ}
    (hx : supportMax e K < x) : sectionRad e K x ≤ modelRad e K x := by
  have hnot : x ∉ Icc (supportMin e K) (supportMax e K) := fun hm ↦ (not_le_of_gt hx) hm.2
  rw [sectionRad_eq_zero_of_notMem_Icc hd hK.isBounded hK.norm_eq_one hnot]
  exact modelRad_nonneg e K x

end OrderAndCrossing

section FlatFaceWitness

/-- Right endpoint `modelRight e₀Two symmHalfCube2 = 1` on `[-1/2, 1/2]^2`. -/
theorem modelRight_symmHalfCube2 : modelRight e₀Two symmHalfCube2 = 1 := by
  rw [modelRight_def, finrank_euclideanSpace_fin, sectionVol_symmHalfCube2_zero,
    volumeReal_halfspace_symmHalfCube2]
  norm_num

/-- Left endpoint `modelLeft e₀Two symmHalfCube2 = 1 - Real.sqrt 2` on `[-1/2, 1/2]^2`. -/
theorem modelLeft_symmHalfCube2 : modelLeft e₀Two symmHalfCube2 = 1 - Real.sqrt 2 := by
  rw [modelLeft_def, modelRight_symmHalfCube2, finrank_euclideanSpace_fin,
    sectionVol_symmHalfCube2_zero]
  norm_num [Real.sqrt_eq_rpow]

/-- Evaluation of `modelRad e₀Two symmHalfCube2` on `[1 - Real.sqrt 2, 1]`. -/
theorem modelRad_symmHalfCube2_of_mem {x : ℝ} (hx : x ∈ Icc (1 - Real.sqrt 2) 1) :
    modelRad e₀Two symmHalfCube2 x = 1 - x := by
  have hx' : x ∈ Icc (modelLeft e₀Two symmHalfCube2) (modelRight e₀Two symmHalfCube2) := by
    rwa [modelLeft_symmHalfCube2, modelRight_symmHalfCube2]
  have hrad0 : sectionRad e₀Two symmHalfCube2 0 = 1 :=
    sectionRad_symmHalfCube2_of_mem ⟨by norm_num, by norm_num⟩
  rw [modelRad_of_mem hx', hrad0, modelRight_symmHalfCube2, one_mul, div_one]

/-- Flat-face witness on `symmHalfCube2 = [-1/2, 1/2]^2` showing why the crossing interval
`(v, b]` cannot be closed to `[v, b]`: for any `v ∈ (0, 1/2]`, `b = 1/2 ∈ [v, 1/2]`, yet
`sectionRad e₀Two symmHalfCube2 (1/2) = 1 > 1/2 = modelRad e₀Two symmHalfCube2 (1/2)`. -/
theorem not_exists_closed_crossing_symmHalfCube2 :
    ¬ ∃ v ∈ Ioc (0 : ℝ) (supportMax e₀Two symmHalfCube2),
      (∀ x ∈ Icc 0 v, modelRad e₀Two symmHalfCube2 x ≤ sectionRad e₀Two symmHalfCube2 x) ∧
      (∀ x ∈ Icc v (supportMax e₀Two symmHalfCube2),
        sectionRad e₀Two symmHalfCube2 x ≤ modelRad e₀Two symmHalfCube2 x) := by
  rintro ⟨v, hv_mem, _, hv_right⟩
  have hb_mem : (1 / 2 : ℝ) ∈ Icc v (supportMax e₀Two symmHalfCube2) := by
    rw [supportMax_symmHalfCube2]
    refine ⟨?_, le_rfl⟩
    simpa [supportMax_symmHalfCube2] using hv_mem.2
  have hle := hv_right (1 / 2) hb_mem
  have hrad : sectionRad e₀Two symmHalfCube2 (1 / 2) = 1 :=
    sectionRad_symmHalfCube2_of_mem ⟨by norm_num, by norm_num⟩
  have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hmod : modelRad e₀Two symmHalfCube2 (1 / 2) = 1 / 2 := by
    rw [modelRad_symmHalfCube2_of_mem ⟨by linarith, by norm_num⟩]
    norm_num
  linarith

end FlatFaceWitness

end Papers.arxiv_2410_12072
