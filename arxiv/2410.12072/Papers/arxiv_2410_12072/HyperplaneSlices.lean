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

public import PaperLib.Geometry.Convex.Grunbaum

import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Section

/-!
# Hyperplane Slices, Section Profiles, and Axial Stretching

Hyperplane slices, section volume and radius profiles, support intervals, Cavalieri integration
formulas, Brunn concavity and full-interval continuity on the closed support interval, and axial
stretching along a unit vector for compact convex bodies in finite-dimensional real inner product
spaces.

## Main declarations (inside `Papers.arxiv_2410_12072`)

- **Hyperplane slices**: `hyperplaneSlice`, `hyperplaneSlice_def`,
  `mem_hyperplaneSlice_iff`, `hyperplaneSlice_empty`,
  `hyperplaneSlice_mono`, `hyperplaneSlice_inter`,
  `hyperplaneSlice_vadd_smul`, `hyperplaneSlice_vadd_orthogonal`,
  `exists_vadd_hyperplaneSlice_vadd`, `hyperplaneSlice_smul`,
  `hyperplaneSlice_subset_closedBall`, `convex_hyperplaneSlice`,
  `isClosed_hyperplaneSlice`, `isCompact_hyperplaneSlice`.
- **Section profiles**: `sectionVol` (`_def`, `_empty`, `_nonneg`, `_mono`, `_vadd_smul`,
  `_vadd`, `_smul`), `sectionRad` (`_def`, `_nonneg`, `_empty`, `_pow_eq`, `_mono`,
  `_vadd`, `_smul`).
- **Support intervals**: `supportMin`, `supportMax` (`_def`,
  `supportMin_le_supportMax`, `image_inner_eq_Icc`, `supportMin_mem_image_inner`,
  `supportMax_mem_image_inner`, `exists_mem_hyperplaneSlice_supportMin`,
  `exists_mem_hyperplaneSlice_supportMax`, `hyperplaneSlice_eq_empty_of_notMem_Icc`,
  `sectionVol_eq_zero_of_notMem_Icc`, `sectionRad_eq_zero_of_notMem_Icc`,
  `supportMin_lt_supportMax`, `zero_mem_Ioo_support_of_barycenter_eq_zero`).
- **Cavalieri integral formulas**: `integrable_sectionVol_of_isBounded`,
  `integrable_sectionVol`, `integrable_mul_sectionVol`, `setIntegral_sectionVol_eq_of_isBounded`,
  `setIntegral_sectionVol_eq`, `integral_sectionVol_eq_of_isBounded`, `integral_sectionVol_eq`,
  `integral_sectionVol_eq_Icc`, `integral_mul_sectionVol_eq`,
  `integral_mul_sectionVol_eq_zero`, `setIntegral_Ici_sectionVol_eq_Icc`,
  `setIntegral_Iic_sectionVol_eq_Icc`, `setIntegral_Iio_sectionVol_eq_Icc`.
- **Brunn concavity & continuity**: `concaveOn_sectionRad`,
  `continuousOn_sectionVol`, `continuousOn_sectionRad`,
  `exists_isMaxOn_sectionVol`, `isMaxOn_univ_sectionVol_of_isMaxOn_Icc`,
  `exists_isMaxOn_univ_sectionVol`, `exists_isMaxOn_sectionRad`,
  `exists_isMaxOn_univ_sectionRad`.
- **Axial stretching**: `stretchAlongAxis` (`_def`, `_apply`, `_symm`, `_symm_apply`,
  `_one`, `_apply_self`, `_apply_of_mem_orthogonal`, `inner_stretchAlongAxis`,
  `continuous_stretchAlongAxis`, `hyperplaneSlice_image_stretchAlongAxis`,
  `supportMin_image_stretchAlongAxis_of_pos`, `supportMax_image_stretchAlongAxis_of_pos`,
  `det_stretchAlongAxis`, `volume_image_stretchAlongAxis`, `volume_real_image_stretchAlongAxis`,
  `sectionVol_image_stretchAlongAxis`, `sectionRad_image_stretchAlongAxis`,
  `barycenter_image_stretchAlongAxis`).

## Source correspondence

`main.tex`, Section 2:
- Hyperplane slice $S_x = \{y \in \mathbb{R}^{n-1} : (x, y) \in S\}$ (line 168):
  `hyperplaneSlice`.
- Normalization by stretching or compressing along the axis direction (line 178):
  `stretchAlongAxis` and its determinant, volume, slice, and barycenter laws.
- Support interval $[a, b]$ and section radius function $g(x) = |K_x|^{1/(n-1)}$
  (`\label{defi_n_geq_2}`, lines 186–188): `supportMin`, `supportMax`,
  `sectionVol`, `sectionRad`.
- Concavity and continuity of $g$ on $[a, b]$ (lines 189–199):
  `concaveOn_sectionRad`, `continuousOn_sectionRad`,
  `continuousOn_sectionVol`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_12072

open Convex Filter MeasureTheory Set
open scoped ENNReal Pointwise RealInnerProductSpace Topology

/-! ### 1. Hyperplane slices -/

section HyperplaneSlice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The orthogonal hyperplane slice `{y ∈ (ℝ ∙ e)ᗮ | y + x • e ∈ S}` of `S` at height `x`
along `e`. -/
def hyperplaneSlice (e : E) (S : Set E) (x : ℝ) : Set (ℝ ∙ e)ᗮ :=
  {y : (ℝ ∙ e)ᗮ | (y : E) + x • e ∈ S}

/-- Definitional unfolding lemma for `hyperplaneSlice`. -/
theorem hyperplaneSlice_def (e : E) (S : Set E) (x : ℝ) :
    hyperplaneSlice e S x = {y : (ℝ ∙ e)ᗮ | (y : E) + x • e ∈ S} := rfl

/-- Membership criterion for `hyperplaneSlice`. -/
@[simp, grind =]
theorem mem_hyperplaneSlice_iff {e : E} {S : Set E} {x : ℝ} {y : (ℝ ∙ e)ᗮ} :
    y ∈ hyperplaneSlice e S x ↔ (y : E) + x • e ∈ S := Iff.rfl

/-- Every hyperplane slice of the empty set is empty. -/
@[simp, grind =]
theorem hyperplaneSlice_empty (e : E) (x : ℝ) :
    hyperplaneSlice e (∅ : Set E) x = ∅ := by
  ext y; simp

/-- Monotonicity of `hyperplaneSlice` in the ambient set. -/
@[gcongr]
theorem hyperplaneSlice_mono {e : E} {S T : Set E} (hST : S ⊆ T) (x : ℝ) :
    hyperplaneSlice e S x ⊆ hyperplaneSlice e T x :=
  fun _ hy ↦ hST hy

/-- Hyperplane slices distribute over set intersection. -/
theorem hyperplaneSlice_inter (e : E) (S T : Set E) (x : ℝ) :
    hyperplaneSlice e (S ∩ T) x = hyperplaneSlice e S x ∩ hyperplaneSlice e T x := by
  ext y; simp

/-- Translating along `e` shifts the slice height. -/
theorem hyperplaneSlice_vadd_smul (e : E) (S : Set E) (c x : ℝ) :
    hyperplaneSlice e (c • e +ᵥ S) x = hyperplaneSlice e S (x - c) := by
  ext y
  simp only [mem_hyperplaneSlice_iff, mem_vadd_set, vadd_eq_add]
  refine ⟨fun ⟨z, hz, hzx⟩ ↦ ?_, fun hy ↦ ⟨(y : E) + (x - c) • e, hy, by rw [sub_smul]; abel⟩⟩
  rwa [show (y : E) + (x - c) • e = z by
    rw [sub_smul, ← add_sub_assoc, ← hzx, add_sub_cancel_left]]

/-- Translating by a vector orthogonal to `e` translates the slice in `(ℝ ∙ e)ᗮ`. -/
theorem hyperplaneSlice_vadd_orthogonal (e : E) (a₀ : (ℝ ∙ e)ᗮ) (S : Set E) (x : ℝ) :
    hyperplaneSlice e ((a₀ : E) +ᵥ S) x = a₀ +ᵥ hyperplaneSlice e S x := by
  ext y
  simp only [mem_hyperplaneSlice_iff, mem_vadd_set, vadd_eq_add]
  constructor
  · rintro ⟨z, hz, hzx⟩
    refine ⟨y - a₀, ?_, by abel⟩
    rwa [show ((y - a₀ : (ℝ ∙ e)ᗮ) : E) + x • e = z by
      simp only [Submodule.coe_sub]; rw [sub_add_eq_add_sub, ← hzx, add_sub_cancel_left]]
  · rintro ⟨w, hw, rfl⟩
    exact ⟨(w : E) + x • e, hw, by simp only [Submodule.coe_add]; abel⟩

/-- Translating `S` by any vector `a` translates each slice in `(ℝ ∙ e)ᗮ` and shifts its height
by `⟪e, a⟫`. -/
theorem exists_vadd_hyperplaneSlice_vadd {e : E} (he : ‖e‖ = 1) (a : E) (S : Set E) (x : ℝ) :
    ∃ y₀ : (ℝ ∙ e)ᗮ, hyperplaneSlice e (a +ᵥ S) x = y₀ +ᵥ hyperplaneSlice e S (x - ⟪e, a⟫) := by
  have ha₀ : a - ⟪e, a⟫ • e ∈ (ℝ ∙ e)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, he, one_pow, mul_one, sub_self]
  let y₀ : (ℝ ∙ e)ᗮ := ⟨a - ⟪e, a⟫ • e, ha₀⟩
  refine ⟨y₀, ?_⟩
  rw [show a +ᵥ S = (y₀ : E) +ᵥ (⟪e, a⟫ • e +ᵥ S) by rw [vadd_vadd]; simp [y₀],
    hyperplaneSlice_vadd_orthogonal, hyperplaneSlice_vadd_smul]

/-- Scaling `S` by a nonzero real `r` scales the slice and rescales its height by `r⁻¹`. -/
theorem hyperplaneSlice_smul {e : E} {r : ℝ} (hr : r ≠ 0) (S : Set E) (x : ℝ) :
    hyperplaneSlice e (r • S) x = r • hyperplaneSlice e S (r⁻¹ * x) := by
  ext y
  simp only [mem_hyperplaneSlice_iff, mem_smul_set]
  constructor
  · rintro ⟨z, hz, hzx⟩
    refine ⟨r⁻¹ • y, ?_, by simp [smul_smul, mul_inv_cancel₀ hr]⟩
    have hsub : ((r⁻¹ • y : (ℝ ∙ e)ᗮ) : E) + (r⁻¹ * x) • e = z := by
      simp only [Submodule.coe_smul, ← smul_smul, ← smul_add]
      rw [← hzx, smul_smul, inv_mul_cancel₀ hr, one_smul]
    rwa [hsub]
  · rintro ⟨w, hw, rfl⟩
    exact ⟨(w : E) + (r⁻¹ * x) • e, hw, by
      simp only [Submodule.coe_smul, smul_add, smul_smul, mul_inv_cancel_left₀ hr]⟩

/-- Every slice of a subset of `closedBall 0 R` lies in `closedBall (0 : (ℝ ∙ e)ᗮ) R`. -/
theorem hyperplaneSlice_subset_closedBall {e : E} {S : Set E} {R : ℝ}
    (hS : S ⊆ Metric.closedBall (0 : E) R) (x : ℝ) :
    hyperplaneSlice e S x ⊆ Metric.closedBall (0 : (ℝ ∙ e)ᗮ) R := by
  intro y hy
  have hmem : (y : E) + x • e ∈ Metric.closedBall (0 : E) R := hS hy
  rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
  have hpyth : ‖(y : E)‖ ^ 2 + ‖x • e‖ ^ 2 = ‖(y : E) + x • e‖ ^ 2 := by
    simp_rw [sq]
    exact (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (y : E) (x • e)
      (Submodule.inner_left_of_mem_orthogonal (Submodule.mem_span_singleton.mpr ⟨x, rfl⟩)
        y.property)).symm
  have hsq : ‖y‖ ^ 2 ≤ ‖(y : E) + x • e‖ ^ 2 := by
    change ‖(y : E)‖ ^ 2 ≤ _; nlinarith [sq_nonneg ‖x • e‖]
  exact ((sq_le_sq₀ (norm_nonneg y) (norm_nonneg _)).mp hsq).trans hmem

/-- Hyperplane slices preserve convexity. -/
theorem convex_hyperplaneSlice {e : E} {S : Set E} (hS : Convex ℝ S) (x : ℝ) :
    Convex ℝ (hyperplaneSlice e S x) := by
  intro y hy z hz a b ha hb hab
  rw [mem_hyperplaneSlice_iff]
  have hcomb : ((a • y + b • z : (ℝ ∙ e)ᗮ) : E) + x • e =
      a • ((y : E) + x • e) + b • ((z : E) + x • e) := by
    simp only [Submodule.coe_add, Submodule.coe_smul, smul_add]
    conv_lhs => rw [show x • e = a • (x • e) + b • (x • e) by rw [← add_smul, hab, one_smul]]
    abel
  rw [hcomb]; exact hS hy hz ha hb hab

/-- Hyperplane slices preserve closedness. -/
theorem isClosed_hyperplaneSlice {e : E} {S : Set E} (hS : IsClosed S) (x : ℝ) :
    IsClosed (hyperplaneSlice e S x) :=
  hS.preimage (continuous_subtype_val.add continuous_const)

/-- Hyperplane slices preserve compactness. -/
theorem isCompact_hyperplaneSlice {e : E} {S : Set E} (hS : IsCompact S) (x : ℝ) :
    IsCompact (hyperplaneSlice e S x) := by
  let f : (ℝ ∙ e)ᗮ → E := fun y ↦ (y : E) + x • e
  have hf_iso : Isometry f := Isometry.of_dist_eq fun y z ↦ by
    simp only [f, dist_add_right, Subtype.dist_eq]
  have hf_range : IsClosed (Set.range f) := by
    have hpre : Set.range f = (fun z : E ↦ z - x • e) ⁻¹' ((ℝ ∙ e)ᗮ : Set E) := by
      ext z
      refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hz ↦ ⟨⟨z - x • e, hz⟩, sub_add_cancel z (x • e)⟩⟩
      simp [f, ← hy]
    rw [hpre]
    exact (Submodule.isClosed_orthogonal (ℝ ∙ e)).preimage (continuous_id.sub continuous_const)
  exact Topology.IsClosedEmbedding.isCompact_preimage
    { toIsEmbedding := hf_iso.isEmbedding, isClosed_range := hf_range } hS

end HyperplaneSlice

/-! ### 2. Section volume and radius profiles -/

section SectionProfiles

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The `(n - 1)`-dimensional Lebesgue volume of the hyperplane slice `hyperplaneSlice e S x`. -/
noncomputable def sectionVol (e : E) (S : Set E) (x : ℝ) : ℝ :=
  volume.real (hyperplaneSlice e S x)

/-- Definitional unfolding lemma for `sectionVol`. -/
theorem sectionVol_def (e : E) (S : Set E) (x : ℝ) :
    sectionVol e S x = volume.real (hyperplaneSlice e S x) := rfl

/-- The section volume of the empty set is `0`. -/
@[simp, grind =]
theorem sectionVol_empty (e : E) (x : ℝ) : sectionVol e (∅ : Set E) x = 0 := by
  simp [sectionVol]

/-- Section volumes are always nonnegative. -/
theorem sectionVol_nonneg (e : E) (S : Set E) (x : ℝ) : 0 ≤ sectionVol e S x :=
  measureReal_nonneg

/-- Monotonicity of `sectionVol` for sets contained in a bounded set `T`. -/
theorem sectionVol_mono {e : E} {S T : Set E} (hST : S ⊆ T) (hT : Bornology.IsBounded T)
    (x : ℝ) : sectionVol e S x ≤ sectionVol e T x :=
  measureReal_mono (hyperplaneSlice_mono hST x) (hT.volume_hyperplaneSection_lt_top e x).ne

/-- Translation invariance of `sectionVol` along `e` up to height shift. -/
theorem sectionVol_vadd_smul (e : E) (S : Set E) (c x : ℝ) :
    sectionVol e (c • e +ᵥ S) x = sectionVol e S (x - c) := by
  rw [sectionVol_def, hyperplaneSlice_vadd_smul, sectionVol_def]

/-- Translation invariance of `sectionVol` under general translation. -/
theorem sectionVol_vadd {e : E} (he : ‖e‖ = 1) (a : E) (S : Set E) (x : ℝ) :
    sectionVol e (a +ᵥ S) x = sectionVol e S (x - ⟪e, a⟫) := by
  obtain ⟨y₀, hy₀⟩ := exists_vadd_hyperplaneSlice_vadd he a S x
  simp [sectionVol_def, hy₀, Measure.real]

/-- Scaling law for `sectionVol` under nonzero scalar dilation. -/
theorem sectionVol_smul {e : E} (he : ‖e‖ = 1) {r : ℝ} (hr : r ≠ 0) (S : Set E) (x : ℝ) :
    sectionVol e (r • S) x = |r| ^ (Module.finrank ℝ E - 1) * sectionVol e S (r⁻¹ * x) := by
  have he_ne : e ≠ 0 := fun h ↦ by simp [h] at he
  have hrank : Module.finrank ℝ (ℝ ∙ e)ᗮ = Module.finrank ℝ E - 1 :=
    Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one he_ne
  rw [sectionVol_def, hyperplaneSlice_smul hr, sectionVol_def, Measure.real, Measure.real,
    Measure.addHaar_smul volume r, hrank, abs_pow,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-- The `(n - 1)`-th root of the hyperplane slice volume, `(sectionVol e S x) ^ (1 / (n - 1))`. -/
noncomputable def sectionRad (e : E) (S : Set E) (x : ℝ) : ℝ :=
  (sectionVol e S x) ^ ((Module.finrank ℝ E - 1 : ℕ) : ℝ)⁻¹

/-- Definitional unfolding lemma for `sectionRad`. -/
theorem sectionRad_def (e : E) (S : Set E) (x : ℝ) :
    sectionRad e S x = (sectionVol e S x) ^ ((Module.finrank ℝ E - 1 : ℕ) : ℝ)⁻¹ := rfl

/-- Section radii are always nonnegative. -/
theorem sectionRad_nonneg (e : E) (S : Set E) (x : ℝ) : 0 ≤ sectionRad e S x :=
  Real.rpow_nonneg (sectionVol_nonneg e S x) _

/-- In dimension at least `2`, the section radius of the empty set is `0`. -/
@[simp, grind =]
theorem sectionRad_empty {e : E} (hd : 2 ≤ Module.finrank ℝ E) (x : ℝ) :
    sectionRad e (∅ : Set E) x = 0 := by
  have hne : ((Module.finrank ℝ E - 1 : ℕ) : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  rw [sectionRad_def, sectionVol_empty, Real.zero_rpow hne]

/-- In dimension at least `2`, raising `sectionRad` to the `(n - 1)`-th power recovers
`sectionVol`. -/
theorem sectionRad_pow_eq {e : E} (hd : 2 ≤ Module.finrank ℝ E) (S : Set E) (x : ℝ) :
    sectionRad e S x ^ (Module.finrank ℝ E - 1) = sectionVol e S x := by
  rw [sectionRad_def]
  exact Real.rpow_inv_natCast_pow (sectionVol_nonneg e S x) (by omega)

/-- Monotonicity of `sectionRad` for sets contained in a bounded set `T`. -/
theorem sectionRad_mono {e : E} {S T : Set E} (hST : S ⊆ T) (hT : Bornology.IsBounded T)
    (x : ℝ) : sectionRad e S x ≤ sectionRad e T x :=
  Real.rpow_le_rpow (sectionVol_nonneg e S x) (sectionVol_mono hST hT x) (by positivity)

/-- Translation invariance of `sectionRad` under general translation. -/
theorem sectionRad_vadd {e : E} (he : ‖e‖ = 1) (a : E) (S : Set E) (x : ℝ) :
    sectionRad e (a +ᵥ S) x = sectionRad e S (x - ⟪e, a⟫) := by
  rw [sectionRad_def, sectionVol_vadd he, sectionRad_def]

/-- Scaling law for `sectionRad` under nonzero scalar dilation in dimension at least `2`. -/
theorem sectionRad_smul {e : E} (hd : 2 ≤ Module.finrank ℝ E) (he : ‖e‖ = 1) {r : ℝ}
    (hr : r ≠ 0) (S : Set E) (x : ℝ) :
    sectionRad e (r • S) x = |r| * sectionRad e S (r⁻¹ * x) := by
  rw [sectionRad_def, sectionVol_smul he hr,
    Real.mul_rpow (by positivity) (sectionVol_nonneg e S _),
    Real.pow_rpow_inv_natCast (abs_nonneg r) (by omega), ← sectionRad_def]

end SectionProfiles

/-! ### 3. Support intervals -/

section SupportInterval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The minimum height `inf_{x ∈ K} ⟪e, x⟫` along direction `e`. -/
noncomputable def supportMin (e : E) (K : Set E) : ℝ :=
  sInf ((fun x ↦ ⟪e, x⟫) '' K)

/-- The maximum height `sup_{x ∈ K} ⟪e, x⟫` along direction `e`. -/
noncomputable def supportMax (e : E) (K : Set E) : ℝ :=
  sSup ((fun x ↦ ⟪e, x⟫) '' K)

/-- Definitional unfolding lemma for `supportMin`. -/
theorem supportMin_def (e : E) (K : Set E) :
    supportMin e K = sInf ((fun x ↦ ⟪e, x⟫) '' K) := rfl

/-- Definitional unfolding lemma for `supportMax`. -/
theorem supportMax_def (e : E) (K : Set E) :
    supportMax e K = sSup ((fun x ↦ ⟪e, x⟫) '' K) := rfl

/-- For a bounded nonempty set `K`, `supportMin e K ≤ supportMax e K`. -/
theorem supportMin_le_supportMax {K : Set E} (hK_bdd : Bornology.IsBounded K)
    (hK_ne : K.Nonempty) (e : E) : supportMin e K ≤ supportMax e K := by
  have him_bdd := (innerSL ℝ e).lipschitzWith.isBounded_image hK_bdd
  exact csInf_le_csSup (hK_ne.image _) him_bdd.bddBelow him_bdd.bddAbove

/-- For a nonempty compact convex set `K`, the projection `(fun x ↦ ⟪e, x⟫) '' K` equals the
closed interval `[supportMin e K, supportMax e K]`. -/
theorem image_inner_eq_Icc {K : Set E} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    (hK_ne : K.Nonempty) (e : E) :
    (fun x ↦ ⟪e, x⟫) '' K = Icc (supportMin e K) (supportMax e K) :=
  eq_Icc_of_connected_compact
    ⟨hK_ne.image _, (hK_conv.linear_image (innerₛₗ ℝ e)).isPreconnected⟩
    (hK_comp.image (continuous_const.inner continuous_id))

/-- For a nonempty compact set `K`, `supportMin e K` is attained by some point in `K`. -/
theorem supportMin_mem_image_inner {K : Set E} (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    (e : E) : supportMin e K ∈ (fun x ↦ ⟪e, x⟫) '' K :=
  (hK_comp.image (continuous_const.inner continuous_id)).sInf_mem (hK_ne.image _)

/-- For a nonempty compact set `K`, `supportMax e K` is attained by some point in `K`. -/
theorem supportMax_mem_image_inner {K : Set E} (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    (e : E) : supportMax e K ∈ (fun x ↦ ⟪e, x⟫) '' K :=
  (hK_comp.image (continuous_const.inner continuous_id)).sSup_mem (hK_ne.image _)

private lemma exists_mem_hyperplaneSlice_of_mem_image_inner {K : Set E} {e : E} (he : ‖e‖ = 1)
    {t : ℝ} (ht : t ∈ (fun x ↦ ⟪e, x⟫) '' K) :
    (hyperplaneSlice e K t).Nonempty := by
  obtain ⟨x, hxK, rfl⟩ := ht
  have hx_orth : x - ⟪e, x⟫ • e ∈ (ℝ ∙ e)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, he, one_pow, mul_one, sub_self]
  exact ⟨⟨x - ⟪e, x⟫ • e, hx_orth⟩, by simpa [mem_hyperplaneSlice_iff] using hxK⟩

/-- For a nonempty compact set `K` and unit vector `e`, the slice at `supportMin e K` is
nonempty. -/
theorem exists_mem_hyperplaneSlice_supportMin {K : Set E} (hK_comp : IsCompact K)
    (hK_ne : K.Nonempty) {e : E} (he : ‖e‖ = 1) :
    (hyperplaneSlice e K (supportMin e K)).Nonempty :=
  exists_mem_hyperplaneSlice_of_mem_image_inner he (supportMin_mem_image_inner hK_comp hK_ne e)

/-- For a nonempty compact set `K` and unit vector `e`, the slice at `supportMax e K` is
nonempty. -/
theorem exists_mem_hyperplaneSlice_supportMax {K : Set E} (hK_comp : IsCompact K)
    (hK_ne : K.Nonempty) {e : E} (he : ‖e‖ = 1) :
    (hyperplaneSlice e K (supportMax e K)).Nonempty :=
  exists_mem_hyperplaneSlice_of_mem_image_inner he (supportMax_mem_image_inner hK_comp hK_ne e)

/-- For a bounded set `K` and unit vector `e`, `hyperplaneSlice e K x` is empty outside
`Icc (supportMin e K) (supportMax e K)`. -/
theorem hyperplaneSlice_eq_empty_of_notMem_Icc {K : Set E} (hK_bdd : Bornology.IsBounded K)
    {e : E} (he : ‖e‖ = 1) {x : ℝ}
    (hx : x ∉ Icc (supportMin e K) (supportMax e K)) :
    hyperplaneSlice e K x = ∅ := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact hyperplaneSlice_empty e x
  have him_bdd := (innerSL ℝ e).lipschitzWith.isBounded_image hK_bdd
  refine eq_empty_iff_forall_notMem.mpr fun y hy ↦ hx ?_
  have hinner : ⟪e, (y : E) + x • e⟫ = x := by
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property, zero_add]
  have hmem : x ∈ (fun z ↦ ⟪e, z⟫) '' K := ⟨(y : E) + x • e, hy, hinner⟩
  exact ⟨csInf_le him_bdd.bddBelow hmem, le_csSup him_bdd.bddAbove hmem⟩

end SupportInterval

section SupportIntervalMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A hyperplane `{x : E | ⟪e, x⟫ = 0}` has zero Lebesgue measure when `‖e‖ = 1`. -/
private lemma volume_hyperplane_eq_zero {e : E} (he : ‖e‖ = 1) :
    volume {x : E | ⟪e, x⟫ = 0} = 0 := by
  have hsub : {x : E | ⟪e, x⟫ = 0} = ((ℝ ∙ e)ᗮ : Set E) := by
    ext x; simp [Submodule.mem_orthogonal_singleton_iff_inner_right]
  have hne_top : (ℝ ∙ e)ᗮ ≠ ⊤ := fun htop ↦ by
    have hmem : e ∈ (ℝ ∙ e)ᗮ := htop ▸ Submodule.mem_top
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_self_eq_norm_sq, he] at hmem
    norm_num at hmem
  rw [hsub]
  exact Measure.addHaar_submodule volume (ℝ ∙ e)ᗮ hne_top

/-- For a bounded set `K` and unit vector `e`, `sectionVol e K` vanishes outside
`Icc (supportMin e K) (supportMax e K)`. -/
theorem sectionVol_eq_zero_of_notMem_Icc {K : Set E} (hK_bdd : Bornology.IsBounded K)
    {e : E} (he : ‖e‖ = 1) {x : ℝ}
    (hx : x ∉ Icc (supportMin e K) (supportMax e K)) :
    sectionVol e K x = 0 := by
  rw [sectionVol_def, hyperplaneSlice_eq_empty_of_notMem_Icc hK_bdd he hx, measureReal_empty]

/-- In dimension at least `2`, for a bounded set `K` and unit vector `e`, `sectionRad e K`
vanishes outside `Icc (supportMin e K) (supportMax e K)`. -/
theorem sectionRad_eq_zero_of_notMem_Icc {K : Set E} (hd : 2 ≤ Module.finrank ℝ E)
    (hK_bdd : Bornology.IsBounded K) {e : E} (he : ‖e‖ = 1) {x : ℝ}
    (hx : x ∉ Icc (supportMin e K) (supportMax e K)) :
    sectionRad e K x = 0 := by
  have hne : ((Module.finrank ℝ E - 1 : ℕ) : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  rw [sectionRad_def, sectionVol_eq_zero_of_notMem_Icc hK_bdd he hx, Real.zero_rpow hne]

/-- For a bounded set `K` of positive volume and unit vector `e`, `supportMin e K < supportMax e K`.
-/
theorem supportMin_lt_supportMax {K : Set E} (hK_bdd : Bornology.IsBounded K)
    (hK_vol : 0 < volume.real K) {e : E} (he : ‖e‖ = 1) :
    supportMin e K < supportMax e K := by
  have hK_ne : K.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hK_vol
  refine lt_of_le_of_ne (supportMin_le_supportMax hK_bdd hK_ne e) fun heq ↦ ?_
  have him_bdd := (innerSL ℝ e).lipschitzWith.isBounded_image hK_bdd
  have hsub : K ⊆ supportMin e K • e +ᵥ {x : E | ⟪e, x⟫ = 0} := by
    intro x hx
    have hinner : ⟪e, x⟫ = supportMin e K := le_antisymm
      ((le_csSup him_bdd.bddAbove ⟨x, hx, rfl⟩).trans heq.symm.le)
      (csInf_le him_bdd.bddBelow ⟨x, hx, rfl⟩)
    refine ⟨x - supportMin e K • e, ?_, by simp [vadd_eq_add]⟩
    simp [inner_sub_right, inner_smul_right, he, hinner]
  have hzero : volume K = 0 :=
    measure_mono_null hsub (by rw [measure_vadd, volume_hyperplane_eq_zero he])
  simp [Measure.real, hzero] at hK_vol

/-- If `K` is compact of positive volume with `barycenter K = 0` and `‖e‖ = 1`, then
`0 ∈ Ioo (supportMin e K) (supportMax e K)`. -/
theorem zero_mem_Ioo_support_of_barycenter_eq_zero {K : Set E} (hK_comp : IsCompact K)
    (hK_vol : 0 < volume.real K) (hK_bar : barycenter K = 0) {e : E} (he : ‖e‖ = 1) :
    (0 : ℝ) ∈ Ioo (supportMin e K) (supportMax e K) := by
  have him_bdd := (innerSL ℝ e).lipschitzWith.isBounded_image hK_comp.isBounded
  have hK_int_id : IntegrableOn (fun x : E ↦ x) K :=
    continuous_id.continuousOn.integrableOn_compact hK_comp
  have hinner_zero : ∫ x in K, ⟪e, x⟫ = 0 := by
    have hbar0 : ∫ x in K, x = 0 := by
      have hb := hK_bar; rw [barycenter_def] at hb
      exact (smul_eq_zero.mp hb).resolve_left (inv_ne_zero hK_vol.ne')
    have hcomm : ∫ x in K, ⟪e, x⟫ = ⟪e, ∫ x in K, x⟫ :=
      (InnerProductSpace.toDual ℝ E e).integral_comp_comm hK_int_id
    rw [hcomm, hbar0, inner_zero_right]
  have hK_int_in : IntegrableOn (fun x : E ↦ ⟪e, x⟫) K :=
    (innerSL ℝ e).continuous.continuousOn.integrableOn_compact hK_comp
  have hdiff_pos : 0 < volume (K \ {x : E | ⟪e, x⟫ = 0}) := by
    rw [measure_sdiff_null (volume_hyperplane_eq_zero he), pos_iff_ne_zero]
    intro hz; simp [Measure.real, hz] at hK_vol
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    have hpos_int : 0 < ∫ x in K, ⟪e, x⟫ := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem hK_comp.isClosed.measurableSet fun x hx ↦
          hle.trans (csInf_le him_bdd.bddBelow ⟨x, hx, rfl⟩)) hK_int_in]
      exact hdiff_pos.trans_le (measure_mono fun x hx ↦ ⟨hx.2, hx.1⟩)
    linarith
  · by_contra hge; push Not at hge
    have hnp : ∀ x ∈ K, 0 ≤ -⟪e, x⟫ := fun x hx ↦
      neg_nonneg.mpr ((le_csSup him_bdd.bddAbove ⟨x, hx, rfl⟩).trans hge)
    have hpos_int : 0 < ∫ x in K, -⟪e, x⟫ := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem hK_comp.isClosed.measurableSet hnp) hK_int_in.neg]
      exact hdiff_pos.trans_le (measure_mono fun x hx ↦ ⟨neg_ne_zero.mpr hx.2, hx.1⟩)
    rw [integral_neg, hinner_zero, neg_zero] at hpos_int; exact lt_irrefl 0 hpos_int

end SupportIntervalMeasure

/-! ### 4. Cavalieri integral formulas -/

section Cavalieri

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The section volume profile `sectionVol e S` of a bounded Borel set is integrable on `ℝ`. -/
theorem integrable_sectionVol_of_isBounded {S : Set E} (hS_meas : MeasurableSet S)
    (hS_bdd : Bornology.IsBounded S) {e : E} (he : ‖e‖ = 1) :
    Integrable (sectionVol e S) := by
  have hm := TauCeti.measurable_volume_hyperplaneSection e he hS_meas
  refine integrable_toReal_of_lintegral_ne_top hm.aemeasurable ?_
  simp_rw [hyperplaneSlice_def]
  rw [← TauCeti.volume_eq_lintegral_volume_hyperplaneSection e he hS_meas.nullMeasurableSet]
  obtain ⟨R, hSR⟩ := hS_bdd.subset_closedBall (0 : E)
  exact (lt_of_le_of_lt (measure_mono hSR)
    (isCompact_closedBall (0 : E) R).measure_lt_top).ne

/-- The section volume profile `sectionVol e K` of a compact set is integrable on `ℝ`. -/
theorem integrable_sectionVol {K : Set E} (hK_comp : IsCompact K) {e : E} (he : ‖e‖ = 1) :
    Integrable (sectionVol e K) :=
  integrable_sectionVol_of_isBounded hK_comp.isClosed.measurableSet hK_comp.isBounded he

/-- The first-moment integrand `x ↦ x * sectionVol e K x` of a compact set is integrable on `ℝ`.
-/
theorem integrable_mul_sectionVol {K : Set E} (hK_comp : IsCompact K) {e : E} (he : ‖e‖ = 1) :
    Integrable (fun x ↦ x * sectionVol e K x) := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · simp [sectionVol_empty]
  set a := supportMin e K; set b := supportMax e K
  have h1 : IntegrableOn (fun x ↦ x * sectionVol e K x) (Icc a b) := by
    have hM : ∀ x ∈ Icc a b, ‖x‖ ≤ max |a| |b| := fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hx.1, neg_abs_le a, le_max_left |a| |b|],
             by linarith [hx.2, le_abs_self b, le_max_right |a| |b|]⟩
    exact (integrable_sectionVol hK_comp he).integrableOn.bdd_mul
      continuous_id.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Icc hM)
  refine (integrableOn_iff_integrable_of_support_subset (s := Icc a b) fun x hx ↦ ?_).mp h1
  by_contra hnot
  exact hx (by simp [sectionVol_eq_zero_of_notMem_Icc hK_comp.isBounded he hnot])

/-- Cavalieri's formula over any Borel set `I ⊆ ℝ` for a bounded Borel set `S ⊆ E`:
`∫ x in I, sectionVol e S x = volume.real {x ∈ S | ⟪e, x⟫ ∈ I}`. -/
theorem setIntegral_sectionVol_eq_of_isBounded {S : Set E} (hS_meas : MeasurableSet S)
    (hS_bdd : Bornology.IsBounded S) {e : E} (he : ‖e‖ = 1) {I : Set ℝ}
    (hI : MeasurableSet I) :
    ∫ x in I, sectionVol e S x = volume.real {x ∈ S | ⟪e, x⟫ ∈ I} := by
  have hfin (t : ℝ) := (hS_bdd.volume_hyperplaneSection_lt_top e t).ne
  have hlin : ∫⁻ t in I, volume {y : (ℝ ∙ e)ᗮ | (y : E) + t • e ∈ S} =
      ENNReal.ofReal (∫ t in I, sectionVol e S t) := by
    rw [ofReal_integral_eq_lintegral_ofReal
      (integrable_sectionVol_of_isBounded hS_meas hS_bdd he).integrableOn
      (ae_of_all _ fun _ ↦ sectionVol_nonneg e S _)]
    refine setLIntegral_congr_fun hI fun t _ ↦ ?_
    rw [sectionVol_def, hyperplaneSlice_def, Measure.real, ENNReal.ofReal_toReal (hfin t)]
  rw [measureReal_def, TauCeti.volume_sep_inner_mem_eq_setLIntegral e he
    hS_meas.nullMeasurableSet hI, hlin]
  exact (ENNReal.toReal_ofReal (setIntegral_nonneg hI fun _ _ ↦ sectionVol_nonneg e S _)).symm

/-- Cavalieri's formula over any Borel set `I ⊆ ℝ`:
`∫ x in I, sectionVol e K x = volume.real {x ∈ K | ⟪e, x⟫ ∈ I}`. -/
theorem setIntegral_sectionVol_eq {K : Set E} (hK_comp : IsCompact K) {e : E} (he : ‖e‖ = 1)
    {I : Set ℝ} (hI : MeasurableSet I) :
    ∫ x in I, sectionVol e K x = volume.real {x ∈ K | ⟪e, x⟫ ∈ I} :=
  setIntegral_sectionVol_eq_of_isBounded hK_comp.isClosed.measurableSet hK_comp.isBounded he hI

/-- Cavalieri's formula over `ℝ` for a bounded Borel set `S ⊆ E`:
`∫ x, sectionVol e S x = volume.real S`. -/
theorem integral_sectionVol_eq_of_isBounded {S : Set E} (hS_meas : MeasurableSet S)
    (hS_bdd : Bornology.IsBounded S) {e : E} (he : ‖e‖ = 1) :
    ∫ x, sectionVol e S x = volume.real S := by
  simpa using setIntegral_sectionVol_eq_of_isBounded hS_meas hS_bdd he MeasurableSet.univ

/-- Cavalieri's formula over `ℝ`: `∫ x, sectionVol e K x = volume.real K`. -/
theorem integral_sectionVol_eq {K : Set E} (hK_comp : IsCompact K) {e : E} (he : ‖e‖ = 1) :
    ∫ x, sectionVol e K x = volume.real K :=
  integral_sectionVol_eq_of_isBounded hK_comp.isClosed.measurableSet hK_comp.isBounded he

/-- The total integral of `sectionVol e K` equals its integral over the support interval
`Icc (supportMin e K) (supportMax e K)`. -/
theorem integral_sectionVol_eq_Icc {K : Set E} (hK_comp : IsCompact K) {e : E} (he : ‖e‖ = 1) :
    ∫ x, sectionVol e K x = ∫ x in Icc (supportMin e K) (supportMax e K), sectionVol e K x := by
  rw [← integral_indicator measurableSet_Icc]
  congr 1; ext x
  by_cases hx : x ∈ Icc (supportMin e K) (supportMax e K)
  · simp [hx]
  · simp [hx, sectionVol_eq_zero_of_notMem_Icc hK_comp.isBounded he hx]

/-- First moment along a unit vector `e` via orthogonal slicing:
`∫ x, x * sectionVol e K x = ∫ x in K, ⟪e, x⟫`. -/
theorem integral_mul_sectionVol_eq {K : Set E} (hK_comp : IsCompact K) {e : E} (he : ‖e‖ = 1) :
    ∫ x, x * sectionVol e K x = ∫ x in K, ⟪e, x⟫ := by
  let Φ := TauCeti.orthogonalLineEquiv e he
  have hΦ_mp : MeasurePreserving Φ (volume.prod volume) volume :=
    TauCeti.measurePreserving_orthogonalLineEquiv e he
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have hK_int : IntegrableOn (fun x : E ↦ ⟪e, x⟫) K :=
    (innerSL ℝ e).continuous.continuousOn.integrableOn_compact hK_comp
  have hcomp_int : Integrable (fun p : (ℝ ∙ e)ᗮ × ℝ ↦
      K.indicator (fun x : E ↦ ⟪e, x⟫) (Φ p)) (volume.prod volume) :=
    hΦ_mp.integrable_comp_of_integrable ((integrable_indicator_iff hK_meas).mpr hK_int)
  symm
  calc ∫ x in K, ⟪e, x⟫
      = ∫ x, K.indicator (fun x : E ↦ ⟪e, x⟫) x := (integral_indicator hK_meas).symm
    _ = ∫ p : (ℝ ∙ e)ᗮ × ℝ, K.indicator (fun x : E ↦ ⟪e, x⟫) (Φ p) ∂(volume.prod volume) :=
        (hΦ_mp.integral_comp Φ.toHomeomorph.measurableEmbedding _).symm
    _ = ∫ t : ℝ, ∫ y : (ℝ ∙ e)ᗮ, K.indicator (fun x : E ↦ ⟪e, x⟫) (Φ (y, t)) :=
        integral_prod_symm _ hcomp_int
    _ = ∫ t : ℝ, t * sectionVol e K t := by
        congr 1; ext t
        have hsec_meas : MeasurableSet (hyperplaneSlice e K t) :=
          hK_meas.preimage (continuous_subtype_val.add continuous_const).measurable
        have hpt (y : (ℝ ∙ e)ᗮ) : K.indicator (fun x : E ↦ ⟪e, x⟫) (Φ (y, t)) =
            (hyperplaneSlice e K t).indicator (fun _ ↦ t) y := by
          simp only [Φ, TauCeti.orthogonalLineEquiv_apply]
          by_cases hy : (y : E) + t • e ∈ K
          · simp [hy, TauCeti.inner_add_smul e he y t]
          · simp [hy]
        simp_rw [hpt]
        rw [integral_indicator hsec_meas, setIntegral_const, smul_eq_mul, mul_comm, sectionVol_def]

/-- For a compact set `K` with `barycenter K = 0` and a unit vector `e`,
`∫ x, x * sectionVol e K x = 0`. -/
theorem integral_mul_sectionVol_eq_zero {K : Set E} (hK_comp : IsCompact K)
    (hK_bar : barycenter K = 0) {e : E} (he : ‖e‖ = 1) :
    ∫ x, x * sectionVol e K x = 0 := by
  rw [integral_mul_sectionVol_eq hK_comp he]
  rcases (measureReal_nonneg (μ := volume) (s := K)).eq_or_lt with hvol0 | hvol_pos
  · have hmeas0 : volume K = 0 := by
      have h := hvol0.symm; rw [Measure.real, ENNReal.toReal_eq_zero_iff] at h
      exact h.resolve_right hK_comp.measure_lt_top.ne
    simp [Measure.restrict_eq_zero.mpr hmeas0]
  · have hbar0 : ∫ x in K, x = 0 := by
      have hb := hK_bar; rw [barycenter_def] at hb
      exact (smul_eq_zero.mp hb).resolve_left (inv_ne_zero hvol_pos.ne')
    have hcomm : ∫ x in K, ⟪e, x⟫ = ⟪e, ∫ x in K, x⟫ :=
      (InnerProductSpace.toDual ℝ E e).integral_comp_comm
        (continuous_id.continuousOn.integrableOn_compact hK_comp)
    rw [hcomm, hbar0, inner_zero_right]

/-- Restricting `sectionVol e K` to `Ici 0` equals restricting it to `Icc 0 (supportMax e K)`. -/
theorem setIntegral_Ici_sectionVol_eq_Icc {K : Set E} (hK_comp : IsCompact K)
    {e : E} (he : ‖e‖ = 1) :
    ∫ x in Ici (0 : ℝ), sectionVol e K x =
      ∫ x in Icc (0 : ℝ) (supportMax e K), sectionVol e K x := by
  rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Icc]
  congr 1; ext x
  by_cases h0 : 0 ≤ x
  · by_cases hb : x ≤ supportMax e K
    · simp [h0, hb]
    · have hx : x ∉ Icc (supportMin e K) (supportMax e K) := fun h ↦ hb h.2
      simp [h0, hb, sectionVol_eq_zero_of_notMem_Icc hK_comp.isBounded he hx]
  · simp [h0]

/-- Restricting `sectionVol e K` to `Iic 0` equals restricting it to `Icc (supportMin e K) 0`. -/
theorem setIntegral_Iic_sectionVol_eq_Icc {K : Set E} (hK_comp : IsCompact K)
    {e : E} (he : ‖e‖ = 1) :
    ∫ x in Iic (0 : ℝ), sectionVol e K x =
      ∫ x in Icc (supportMin e K) (0 : ℝ), sectionVol e K x := by
  rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Icc]
  congr 1; ext x
  by_cases h0 : x ≤ 0
  · by_cases ha : supportMin e K ≤ x
    · simp [h0, ha]
    · have hx : x ∉ Icc (supportMin e K) (supportMax e K) := fun h ↦ ha h.1
      simp [h0, ha, sectionVol_eq_zero_of_notMem_Icc hK_comp.isBounded he hx]
  · simp [h0]

/-- Restricting `sectionVol e K` to `Iio 0` equals restricting it to `Icc (supportMin e K) 0`. -/
theorem setIntegral_Iio_sectionVol_eq_Icc {K : Set E} (hK_comp : IsCompact K)
    {e : E} (he : ‖e‖ = 1) :
    ∫ x in Iio (0 : ℝ), sectionVol e K x =
      ∫ x in Icc (supportMin e K) (0 : ℝ), sectionVol e K x := by
  rw [setIntegral_congr_set Iio_ae_eq_Iic]
  exact setIntegral_Iic_sectionVol_eq_Icc hK_comp he

end Cavalieri

/-! ### 5. Brunn concavity, endpoint continuity, and maximum attainment -/

section BrunnContinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Brunn's concavity principle**: for a compact convex set `K` and unit vector `e`,
`sectionRad e K` is concave on `[supportMin e K, supportMax e K]`. -/
theorem concaveOn_sectionRad {K : Set E} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    {e : E} (he : ‖e‖ = 1) :
    ConcaveOn ℝ (Icc (supportMin e K) (supportMax e K)) (sectionRad e K) := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy a b _ _ hab
    have h0 : supportMin e (∅ : Set E) = 0 ∧ supportMax e (∅ : Set E) = 0 := by
      simp [supportMin, supportMax]
    rw [h0.1, h0.2, Icc_self] at hx hy
    rcases hx with rfl; rcases hy with rfl
    simp only [smul_eq_mul, mul_zero, add_zero, ← add_mul, hab, one_mul, le_refl]
  · rw [← image_inner_eq_Icc hK_conv hK_comp hK_ne e]
    exact hK_conv.concaveOn_volume_real_hyperplaneSection_rpow he
      fun t ↦ (hK_comp.isBounded.volume_hyperplaneSection_lt_top e t).ne

private lemma eventually_sectionVol_lt_add_of_isCompact {K : Set E} (hK_comp : IsCompact K)
    (e : E) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 c, sectionVol e K t < sectionVol e K c + ε := by
  obtain ⟨R, hKR⟩ := hK_comp.isBounded.subset_closedBall (0 : E)
  let B : Set (ℝ ∙ e)ᗮ := Metric.closedBall (0 : (ℝ ∙ e)ᗮ) R
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hB_lt_top : volume B < ∞ := (isCompact_closedBall (0 : (ℝ ∙ e)ᗮ) R).measure_lt_top
  have hsub (t : ℝ) : hyperplaneSlice e K t ⊆ B := hyperplaneSlice_subset_closedBall hKR t
  have hvol_le (t : ℝ) : sectionVol e K t ≤ volume.real B :=
    measureReal_mono (hsub t) hB_lt_top.ne
  by_cases hfull : sectionVol e K c = volume.real B
  · exact Eventually.of_forall fun t ↦ (hvol_le t).trans_lt (by linarith)
  let L : ℝ := volume.real B - sectionVol e K c
  have hL_pos : 0 < L := sub_pos.mpr (lt_of_le_of_ne (hvol_le c) hfull)
  let F : ℝ → (ℝ ∙ e)ᗮ → ℝ≥0∞ := fun t ↦ (B \ hyperplaneSlice e K t).indicator 1
  have hS_meas (t : ℝ) : MeasurableSet (hyperplaneSlice e K t) :=
    (isClosed_hyperplaneSlice hK_comp.isClosed t).measurableSet
  have hF_eval (t : ℝ) : ∫⁻ y, F t y = ENNReal.ofReal (volume.real B - sectionVol e K t) := by
    have hS_fin : volume (hyperplaneSlice e K t) ≠ ∞ :=
      ne_top_of_le_ne_top hB_lt_top.ne (measure_mono (hsub t))
    have hdiff_fin : volume (B \ hyperplaneSlice e K t) ≠ ∞ :=
      ne_top_of_le_ne_top hB_lt_top.ne (measure_mono Set.sdiff_subset)
    rw [lintegral_indicator_one (hB_meas.diff (hS_meas t)), ← ENNReal.ofReal_toReal hdiff_fin,
      measure_sdiff (hsub t) (hS_meas t).nullMeasurableSet hS_fin,
      ENNReal.toReal_sub_of_le (measure_mono (hsub t)) hB_lt_top.ne, sectionVol_def,
      Measure.real, Measure.real]
  have hpt (y : (ℝ ∙ e)ᗮ) : F c y ≤ liminf (fun t ↦ F t y) (𝓝 c) := by
    by_cases hy : y ∈ B \ hyperplaneSlice e K c
    · have hnotK : (y : E) + c • e ∈ Kᶜ := by simpa [mem_hyperplaneSlice_iff] using hy.2
      have hev : ∀ᶠ t in 𝓝 c, (y : E) + t • e ∈ Kᶜ :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
          (hK_comp.isClosed.isOpen_compl.mem_nhds hnotK)
      have hlim : Tendsto (fun t ↦ F t y) (𝓝 c) (𝓝 1) := tendsto_const_nhds.congr' <|
        hev.mono fun t ht ↦ by simp [F, hy.1, show y ∉ hyperplaneSlice e K t by simpa]
      rw [hlim.liminf_eq]; simp [F, hy]
    · simp [F, hy]
  have hfatou : ENNReal.ofReal L ≤
      liminf (fun t ↦ ENNReal.ofReal (volume.real B - sectionVol e K t)) (𝓝 c) := by
    calc ENNReal.ofReal L = ∫⁻ y, F c y := (hF_eval c).symm
      _ ≤ ∫⁻ y, liminf (fun t ↦ F t y) (𝓝 c) := lintegral_mono hpt
      _ ≤ liminf (fun t ↦ ∫⁻ y, F t y) (𝓝 c) :=
          lintegral_liminf_le fun t ↦ measurable_const.indicator (hB_meas.diff (hS_meas t))
      _ = liminf (fun t ↦ ENNReal.ofReal (volume.real B - sectionVol e K t)) (𝓝 c) := by
          simp_rw [hF_eval]
  have hev_enn := eventually_lt_of_lt_liminf
    (((ENNReal.ofReal_lt_ofReal_iff hL_pos).mpr (sub_lt_self L hε)).trans_le hfatou)
  refine hev_enn.mono fun t ht ↦ ?_
  have hsub_lt : L - ε < volume.real B - sectionVol e K t := by
    by_contra hle; push Not at hle
    exact (not_le_of_gt ht) (ENNReal.ofReal_le_ofReal hle)
  dsimp only [L] at hsub_lt; linarith

/-- Lower semicontinuity of `sectionVol e K` at the endpoints of `[a, b]` from Brunn's concavity
of `sectionRad e K`. -/
private lemma eventually_sub_lt_sectionVol_endpoints {K : Set E} (hd : 2 ≤ Module.finrank ℝ E)
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) {e : E} (he : ‖e‖ = 1)
    (hab : supportMin e K < supportMax e K) {c : ℝ}
    (hc : c = supportMin e K ∨ c = supportMax e K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[Icc (supportMin e K) (supportMax e K)] c,
      sectionVol e K c - ε < sectionVol e K t := by
  set a := supportMin e K; set b := supportMax e K
  let g := sectionRad e K
  have hconc : ConcaveOn ℝ (Icc a b) g := concaveOn_sectionRad hK_conv hK_comp he
  let L : ℝ → ℝ := fun t ↦ ((b - t) / (b - a)) * g a + ((t - a) / (b - a)) * g b
  have hL_le : ∀ t ∈ Icc a b, L t ≤ g t ∧ 0 ≤ L t := fun t ht ↦ by
    have hba : 0 < b - a := sub_pos.mpr hab
    have hα : 0 ≤ (b - t) / (b - a) := div_nonneg (sub_nonneg.mpr ht.2) hba.le
    have hβ : 0 ≤ (t - a) / (b - a) := div_nonneg (sub_nonneg.mpr ht.1) hba.le
    have hsum : (b - t) / (b - a) + (t - a) / (b - a) = 1 := by
      rw [← add_div, show b - t + (t - a) = b - a by ring, div_self hba.ne']
    have hcomb : ((b - t) / (b - a)) • a + ((t - a) / (b - a)) • b = t := by
      simp only [smul_eq_mul, div_mul_eq_mul_div, ← add_div]
      rw [show (b - t) * a + (t - a) * b = t * (b - a) by ring, mul_div_cancel_right₀ t hba.ne']
    have hc_le := hconc.2 (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hα hβ hsum
    rw [hcomb] at hc_le; simp only [smul_eq_mul] at hc_le
    exact ⟨hc_le, add_nonneg (mul_nonneg hα (sectionRad_nonneg e K a))
      (mul_nonneg hβ (sectionRad_nonneg e K b))⟩
  let k : ℕ := Module.finrank ℝ E - 1
  have hL_pow_c : (L c) ^ k = sectionVol e K c := by
    have hba_ne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    have hLc : L c = g c := by rcases hc with rfl | rfl <;> simp [L, div_self hba_ne]
    rw [hLc]; exact sectionRad_pow_eq hd K c
  have hL_cont : Continuous (fun t : ℝ ↦ (L t) ^ k) := by dsimp only [L]; fun_prop
  have hev_nhds : ∀ᶠ t in 𝓝 c, sectionVol e K c - ε < (L t) ^ k :=
    hL_cont.continuousAt.tendsto.eventually (Ioi_mem_nhds (by linarith [hL_pow_c]))
  filter_upwards [nhdsWithin_le_nhds hev_nhds, eventually_mem_nhdsWithin] with t hlt ht_mem
  refine hlt.trans_le ?_
  rw [← sectionRad_pow_eq hd K t]
  exact pow_le_pow_left₀ (hL_le t ht_mem).2 (hL_le t ht_mem).1 k

/-- For a compact convex set `K` and unit vector `e`, `sectionVol e K` is continuous on the
entire closed support interval `[supportMin e K, supportMax e K]`. -/
theorem continuousOn_sectionVol {K : Set E} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    {e : E} (he : ‖e‖ = 1) :
    ContinuousOn (sectionVol e K) (Icc (supportMin e K) (supportMax e K)) := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · have h0 : supportMin e (∅ : Set E) = 0 ∧ supportMax e (∅ : Set E) = 0 := by
      simp [supportMin, supportMax]
    rw [h0.1, h0.2, Icc_self]; exact continuousOn_singleton _ _
  have he_ne : e ≠ 0 := fun h ↦ by simp [h] at he
  have hfin_pos : 0 < Module.finrank ℝ E := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨e, he_ne⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hfin_pos) with hfin1 | hfin2
  · have hrank0 : Module.finrank ℝ (ℝ ∙ e)ᗮ = 0 := by
      rw [Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one he_ne, ← hfin1]
    have : Subsingleton (ℝ ∙ e)ᗮ := Module.finrank_zero_iff.mp hrank0
    refine continuousOn_const (c := volume.real (univ : Set (ℝ ∙ e)ᗮ)).congr fun x hx ↦ ?_
    rw [← image_inner_eq_Icc hK_conv hK_comp hK_ne e] at hx
    obtain ⟨y, hy⟩ := exists_mem_hyperplaneSlice_of_mem_image_inner he hx
    rw [sectionVol_def, Subsingleton.eq_univ_of_nonempty ⟨y, hy⟩]
  · set a := supportMin e K; set b := supportMax e K
    rcases (supportMin_le_supportMax hK_comp.isBounded hK_ne e).eq_or_lt with heq | hab
    · change a = b at heq; rw [heq, Icc_self]; exact continuousOn_singleton _ _
    intro c hc
    by_cases h_end : c = a ∨ c = b
    · rw [Metric.continuousWithinAt_iff]; intro ε hε
      have hup : ∀ᶠ t in 𝓝[Icc a b] c, sectionVol e K t < sectionVol e K c + ε :=
        nhdsWithin_le_nhds (eventually_sectionVol_lt_add_of_isCompact hK_comp e c hε)
      have hlo := eventually_sub_lt_sectionVol_endpoints hfin2 hK_conv hK_comp he hab h_end hε
      obtain ⟨δ₁, hδ₁, h1⟩ := Metric.mem_nhdsWithin_iff.mp (hup.and hlo)
      refine ⟨δ₁, hδ₁, fun t ht_mem ht_dist ↦ ?_⟩
      obtain ⟨ht_up, ht_lo⟩ := h1 ⟨ht_dist, ht_mem⟩
      rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩
    · push Not at h_end
      have hc_Ioo : c ∈ Ioo a b :=
        ⟨lt_of_le_of_ne hc.1 (Ne.symm h_end.1), lt_of_le_of_ne hc.2 h_end.2⟩
      have hcont_int : ContinuousOn (sectionVol e K) (Ioo a b) := by
        have h := hK_conv.continuousOn_volume_real_hyperplaneSection he
        rwa [image_inner_eq_Icc hK_conv hK_comp hK_ne e, interior_Icc] at h
      exact (hcont_int.continuousAt (isOpen_Ioo.mem_nhds hc_Ioo)).continuousWithinAt

/-- In dimension at least `2`, for a compact convex set `K` and unit vector `e`, `sectionRad e K`
is continuous on `[supportMin e K, supportMax e K]`. -/
theorem continuousOn_sectionRad {K : Set E} (hd : 2 ≤ Module.finrank ℝ E) (hK_conv : Convex ℝ K)
    (hK_comp : IsCompact K) {e : E} (he : ‖e‖ = 1) :
    ContinuousOn (sectionRad e K) (Icc (supportMin e K) (supportMax e K)) := by
  have hexp : 0 < ((Module.finrank ℝ E - 1 : ℕ) : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  exact (Real.continuous_rpow_const hexp.le).comp_continuousOn
    (continuousOn_sectionVol hK_conv hK_comp he)

/-- Attainment of the maximum slice volume on `[supportMin e K, supportMax e K]`. -/
theorem exists_isMaxOn_sectionVol {K : Set E} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    {e : E} (he : ‖e‖ = 1) :
    ∃ x₁ ∈ Icc (supportMin e K) (supportMax e K),
      IsMaxOn (sectionVol e K) (Icc (supportMin e K) (supportMax e K)) x₁ := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · refine ⟨0, ?_, fun x _ ↦ by simp⟩
    simp [supportMin, supportMax]
  exact isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (supportMin_le_supportMax hK_comp.isBounded hK_ne e))
    (continuousOn_sectionVol hK_conv hK_comp he)

/-- A maximizer of `sectionVol e K` on `[supportMin e K, supportMax e K]` maximizes
`sectionVol e K` on all of `ℝ`. -/
theorem isMaxOn_univ_sectionVol_of_isMaxOn_Icc {K : Set E} (hK_bdd : Bornology.IsBounded K)
    {e : E} (he : ‖e‖ = 1) {x₁ : ℝ}
    (hx₁ : IsMaxOn (sectionVol e K) (Icc (supportMin e K) (supportMax e K)) x₁) :
    IsMaxOn (sectionVol e K) Set.univ x₁ := by
  intro x _
  change sectionVol e K x ≤ sectionVol e K x₁
  by_cases hx : x ∈ Icc (supportMin e K) (supportMax e K)
  · exact hx₁ hx
  · rw [sectionVol_eq_zero_of_notMem_Icc hK_bdd he hx]
    exact sectionVol_nonneg e K x₁

/-- Attainment of the global maximum of `sectionVol e K` at some point in
`[supportMin e K, supportMax e K]`. -/
theorem exists_isMaxOn_univ_sectionVol {K : Set E} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    {e : E} (he : ‖e‖ = 1) :
    ∃ x₁ ∈ Icc (supportMin e K) (supportMax e K), IsMaxOn (sectionVol e K) Set.univ x₁ := by
  obtain ⟨x₁, hx₁_mem, hx₁_max⟩ := exists_isMaxOn_sectionVol hK_conv hK_comp he
  exact ⟨x₁, hx₁_mem, isMaxOn_univ_sectionVol_of_isMaxOn_Icc hK_comp.isBounded he hx₁_max⟩

/-- Attainment of the maximum slice radius on `[supportMin e K, supportMax e K]`. -/
theorem exists_isMaxOn_sectionRad {K : Set E} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    {e : E} (he : ‖e‖ = 1) :
    ∃ x₁ ∈ Icc (supportMin e K) (supportMax e K),
      IsMaxOn (sectionRad e K) (Icc (supportMin e K) (supportMax e K)) x₁ := by
  obtain ⟨x₁, hx₁_mem, hx₁_max⟩ := exists_isMaxOn_sectionVol hK_conv hK_comp he
  refine ⟨x₁, hx₁_mem, fun x hx ↦ ?_⟩
  exact Real.rpow_le_rpow (sectionVol_nonneg e K x) (hx₁_max hx) (by positivity)

/-- Attainment of the global maximum of `sectionRad e K` at some point in
`[supportMin e K, supportMax e K]`. -/
theorem exists_isMaxOn_univ_sectionRad {K : Set E} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    {e : E} (he : ‖e‖ = 1) :
    ∃ x₁ ∈ Icc (supportMin e K) (supportMax e K), IsMaxOn (sectionRad e K) Set.univ x₁ := by
  obtain ⟨x₁, hx₁_mem, hx₁_max⟩ := exists_isMaxOn_univ_sectionVol hK_conv hK_comp he
  refine ⟨x₁, hx₁_mem, fun x _ ↦ ?_⟩
  exact Real.rpow_le_rpow (sectionVol_nonneg e K x) (hx₁_max (mem_univ x)) (by positivity)

end BrunnContinuity

/-! ### 6. Axial stretching along a unit vector -/

section StretchAlongAxis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Linear stretching / compression by a nonzero factor `α` along the unit direction `e`:
`x ↦ x + ((α - 1) * ⟪e, x⟫) • e`. -/
noncomputable def stretchAlongAxis (e : E) (he : ‖e‖ = 1) (α : ℝ) (hα : α ≠ 0) :
    E ≃ₗ[ℝ] E where
  toFun x := x + ((α - 1) * ⟪e, x⟫) • e
  invFun x := x + ((α⁻¹ - 1) * ⟪e, x⟫) • e
  map_add' x y := by rw [inner_add_right, mul_add, add_smul]; abel
  map_smul' c x := by
    simp only [RingHom.id_apply, inner_smul_right, smul_add, smul_smul]; congr 1; ring_nf
  left_inv x := by
    dsimp only
    have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
    have hinner : ⟪e, x + ((α - 1) * ⟪e, x⟫) • e⟫ = α * ⟪e, x⟫ := by
      rw [inner_add_right, inner_smul_right, hee, mul_one]; ring
    rw [hinner, add_assoc, ← add_smul, show (α - 1) * ⟪e, x⟫ + (α⁻¹ - 1) * (α * ⟪e, x⟫) = 0 by
      linear_combination (⟪e, x⟫) * inv_mul_cancel₀ hα, zero_smul, add_zero]
  right_inv x := by
    dsimp only
    have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
    have hinner : ⟪e, x + ((α⁻¹ - 1) * ⟪e, x⟫) • e⟫ = α⁻¹ * ⟪e, x⟫ := by
      rw [inner_add_right, inner_smul_right, hee, mul_one]; ring
    rw [hinner, add_assoc, ← add_smul, show (α⁻¹ - 1) * ⟪e, x⟫ + (α - 1) * (α⁻¹ * ⟪e, x⟫) = 0 by
      linear_combination (⟪e, x⟫) * mul_inv_cancel₀ hα, zero_smul, add_zero]

/-- Definitional unfolding lemma for `stretchAlongAxis`. -/
theorem stretchAlongAxis_def (e : E) (he : ‖e‖ = 1) (α : ℝ) (hα : α ≠ 0) (x : E) :
    stretchAlongAxis e he α hα x = x + ((α - 1) * ⟪e, x⟫) • e := rfl

/-- Evaluation of `stretchAlongAxis`. -/
@[simp, grind =]
theorem stretchAlongAxis_apply (e : E) (he : ‖e‖ = 1) (α : ℝ) (hα : α ≠ 0) (x : E) :
    stretchAlongAxis e he α hα x = x + ((α - 1) * ⟪e, x⟫) • e := rfl

/-- The inverse of `stretchAlongAxis` with factor `α` is axial stretching with factor `α⁻¹`. -/
@[simp, grind =]
theorem stretchAlongAxis_symm (e : E) (he : ‖e‖ = 1) (α : ℝ) (hα : α ≠ 0) :
    (stretchAlongAxis e he α hα).symm = stretchAlongAxis e he α⁻¹ (inv_ne_zero hα) := by
  ext x; rfl

/-- Evaluation of the inverse of `stretchAlongAxis`. -/
@[simp, grind =]
theorem stretchAlongAxis_symm_apply (e : E) (he : ‖e‖ = 1) (α : ℝ) (hα : α ≠ 0) (x : E) :
    (stretchAlongAxis e he α hα).symm x = x + ((α⁻¹ - 1) * ⟪e, x⟫) • e := rfl

/-- Stretching by `1` is the identity equivalence. -/
@[simp, grind =]
theorem stretchAlongAxis_one (e : E) (he : ‖e‖ = 1) :
    stretchAlongAxis e he 1 one_ne_zero = LinearEquiv.refl ℝ E := by
  ext x; simp

/-- `stretchAlongAxis` scales the axis vector `e` by `α`. -/
theorem stretchAlongAxis_apply_self (e : E) (he : ‖e‖ = 1) (α : ℝ) (hα : α ≠ 0) :
    stretchAlongAxis e he α hα e = α • e := by
  rw [stretchAlongAxis_apply, real_inner_self_eq_norm_sq, he, one_pow, mul_one, sub_smul, one_smul,
    add_sub_cancel]

/-- `stretchAlongAxis` fixes every vector in `(ℝ ∙ e)ᗮ`. -/
theorem stretchAlongAxis_apply_of_mem_orthogonal (e : E) (he : ‖e‖ = 1) (α : ℝ) (hα : α ≠ 0)
    {y : E} (hy : y ∈ (ℝ ∙ e)ᗮ) :
    stretchAlongAxis e he α hα y = y := by
  rw [stretchAlongAxis_apply, Submodule.mem_orthogonal_singleton_iff_inner_right.mp hy, mul_zero,
    zero_smul, add_zero]

/-- `stretchAlongAxis` scales the inner product with `e` by `α`. -/
theorem inner_stretchAlongAxis (e : E) (he : ‖e‖ = 1) (α : ℝ) (hα : α ≠ 0) (x : E) :
    ⟪e, stretchAlongAxis e he α hα x⟫ = α * ⟪e, x⟫ := by
  rw [stretchAlongAxis_apply, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, he,
    one_pow, mul_one]
  ring

/-- `stretchAlongAxis` is continuous. -/
theorem continuous_stretchAlongAxis (e : E) (he : ‖e‖ = 1) (α : ℝ) (hα : α ≠ 0) :
    Continuous (stretchAlongAxis e he α hα) := by
  rw [show (stretchAlongAxis e he α hα : E → E) = fun x ↦ x + ((α - 1) * ⟪e, x⟫) • e from
    funext (stretchAlongAxis_apply e he α hα)]
  fun_prop

/-- Hyperplane slices transform under `stretchAlongAxis` by rescaling the slice height by `α⁻¹`.
-/
theorem hyperplaneSlice_image_stretchAlongAxis (e : E) (he : ‖e‖ = 1) (α : ℝ) (hα : α ≠ 0)
    (S : Set E) (x : ℝ) :
    hyperplaneSlice e (stretchAlongAxis e he α hα '' S) x = hyperplaneSlice e S (α⁻¹ * x) := by
  ext y
  rw [mem_hyperplaneSlice_iff, mem_hyperplaneSlice_iff]
  constructor
  · rintro ⟨z, hz, hzx⟩
    have hzx' := congrArg (stretchAlongAxis e he α hα).symm hzx
    rw [LinearEquiv.symm_apply_apply, stretchAlongAxis_symm, map_add, map_smul,
      stretchAlongAxis_apply_of_mem_orthogonal e he α⁻¹ (inv_ne_zero hα) y.property,
      stretchAlongAxis_apply_self, smul_smul, mul_comm x α⁻¹] at hzx'
    rwa [hzx'] at hz
  · intro hy
    refine ⟨(y : E) + (α⁻¹ * x) • e, hy, ?_⟩
    rw [map_add, map_smul, stretchAlongAxis_apply_of_mem_orthogonal e he α hα y.property,
      stretchAlongAxis_apply_self, smul_smul, mul_comm (α⁻¹ * x) α, mul_inv_cancel_left₀ hα]

/-- Under positive axial stretching, `supportMin` scales by `α`. -/
theorem supportMin_image_stretchAlongAxis_of_pos {K : Set E} (hK_comp : IsCompact K)
    (hK_ne : K.Nonempty) (e : E) (he : ‖e‖ = 1) {α : ℝ} (hα : 0 < α) :
    supportMin e (stretchAlongAxis e he α hα.ne' '' K) = α * supportMin e K := by
  have him_bdd := (innerSL ℝ e).lipschitzWith.isBounded_image hK_comp.isBounded
  have hcomp := (hK_comp.image (continuous_stretchAlongAxis e he α hα.ne')).image
    (innerSL ℝ e).continuous
  obtain ⟨x₀, hx₀, hx₀_min⟩ := supportMin_mem_image_inner hK_comp hK_ne e
  dsimp only at hx₀_min
  refine le_antisymm ?_ ?_
  · refine csInf_le hcomp.bddBelow ⟨stretchAlongAxis e he α hα.ne' x₀, ⟨x₀, hx₀, rfl⟩, ?_⟩
    dsimp only; rw [inner_stretchAlongAxis, hx₀_min]
  · refine le_csInf ((hK_ne.image _).image _) ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    dsimp only; rw [inner_stretchAlongAxis]
    exact mul_le_mul_of_nonneg_left (csInf_le him_bdd.bddBelow ⟨x, hx, rfl⟩) hα.le

/-- Under positive axial stretching, `supportMax` scales by `α`. -/
theorem supportMax_image_stretchAlongAxis_of_pos {K : Set E} (hK_comp : IsCompact K)
    (hK_ne : K.Nonempty) (e : E) (he : ‖e‖ = 1) {α : ℝ} (hα : 0 < α) :
    supportMax e (stretchAlongAxis e he α hα.ne' '' K) = α * supportMax e K := by
  have him_bdd := (innerSL ℝ e).lipschitzWith.isBounded_image hK_comp.isBounded
  have hcomp := (hK_comp.image (continuous_stretchAlongAxis e he α hα.ne')).image
    (innerSL ℝ e).continuous
  obtain ⟨x₀, hx₀, hx₀_max⟩ := supportMax_mem_image_inner hK_comp hK_ne e
  dsimp only at hx₀_max
  refine le_antisymm ?_ ?_
  · refine csSup_le ((hK_ne.image _).image _) ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    dsimp only; rw [inner_stretchAlongAxis]
    exact mul_le_mul_of_nonneg_left (le_csSup him_bdd.bddAbove ⟨x, hx, rfl⟩) hα.le
  · refine le_csSup hcomp.bddAbove ⟨stretchAlongAxis e he α hα.ne' x₀, ⟨x₀, hx₀, rfl⟩, ?_⟩
    dsimp only; rw [inner_stretchAlongAxis, hx₀_max]

end StretchAlongAxis

section StretchAlongAxisDet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The determinant of `stretchAlongAxis e he α hα` is `α`. -/
theorem det_stretchAlongAxis (e : E) (he : ‖e‖ = 1) (α : ℝ) (hα : α ≠ 0) :
    LinearMap.det (stretchAlongAxis e he α hα).toLinearMap = α := by
  let X : ℝ →ₗ[ℝ] E := LinearMap.toSpanSingleton ℝ E e
  let Y : E →ₗ[ℝ] ℝ := (α - 1) • (innerₛₗ ℝ e)
  have hT : (stretchAlongAxis e he α hα).toLinearMap = 1 + X ∘ₗ Y := by
    ext x; simp [X, Y, stretchAlongAxis_apply]
  have hR : (1 + Y ∘ₗ X : ℝ →ₗ[ℝ] ℝ) = α • LinearMap.id := by
    apply LinearMap.ext; intro t
    simp only [LinearMap.add_apply, one_apply_eq_self, LinearMap.comp_apply,
      LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, X, Y, LinearMap.toSpanSingleton_apply,
      innerₛₗ_apply_apply, inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    ring
  rw [hT, LinearMap.det_one_add_comp_comm X Y, hR, LinearMap.det_smul, LinearMap.det_id,
    Module.finrank_self, pow_one, mul_one]

end StretchAlongAxisDet

section StretchAlongAxisMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Lebesgue measure scaling under `stretchAlongAxis`. -/
theorem volume_image_stretchAlongAxis (e : E) (he : ‖e‖ = 1) (α : ℝ) (hα : α ≠ 0) (S : Set E) :
    volume (stretchAlongAxis e he α hα '' S) = ENNReal.ofReal |α| * volume S := by
  rw [show stretchAlongAxis e he α hα '' S =
      (stretchAlongAxis e he α hα).toLinearMap '' S from rfl,
    Measure.addHaar_image_linearMap volume (stretchAlongAxis e he α hα).toLinearMap S,
    det_stretchAlongAxis]

/-- Real-valued Lebesgue volume scaling under `stretchAlongAxis`. -/
theorem volume_real_image_stretchAlongAxis (e : E) (he : ‖e‖ = 1) (α : ℝ) (hα : α ≠ 0)
    (S : Set E) :
    volume.real (stretchAlongAxis e he α hα '' S) = |α| * volume.real S := by
  rw [Measure.real, volume_image_stretchAlongAxis, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), Measure.real]

/-- Section volume scaling under `stretchAlongAxis`: `sectionVol` only rescales its
height argument by `α⁻¹`. -/
theorem sectionVol_image_stretchAlongAxis (e : E) (he : ‖e‖ = 1) (α : ℝ) (hα : α ≠ 0)
    (S : Set E) (x : ℝ) :
    sectionVol e (stretchAlongAxis e he α hα '' S) x = sectionVol e S (α⁻¹ * x) := by
  rw [sectionVol_def, hyperplaneSlice_image_stretchAlongAxis, sectionVol_def]

/-- Section radius scaling under `stretchAlongAxis`. -/
theorem sectionRad_image_stretchAlongAxis (e : E) (he : ‖e‖ = 1) (α : ℝ) (hα : α ≠ 0)
    (S : Set E) (x : ℝ) :
    sectionRad e (stretchAlongAxis e he α hα '' S) x = sectionRad e S (α⁻¹ * x) := by
  rw [sectionRad_def, sectionVol_image_stretchAlongAxis, sectionRad_def]

/-- Equivariance of `Convex.barycenter` under `stretchAlongAxis`. -/
theorem barycenter_image_stretchAlongAxis (e : E) (he : ‖e‖ = 1) (α : ℝ) (hα : α ≠ 0)
    (S : Set E) :
    barycenter (stretchAlongAxis e he α hα '' S) = stretchAlongAxis e he α hα (barycenter S) :=
  barycenter_image_linearEquiv (stretchAlongAxis e he α hα) S

end StretchAlongAxisMeasure

end Papers.arxiv_2410_12072
