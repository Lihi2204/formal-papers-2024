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

public import PaperLib.Geometry.Convex.DifferenceBody
public import Papers.arxiv_2410_12072.HyperplaneSlices

/-!
# Normalized Convex Bodies, Affine Normalization, and the 2D Cube Witness

Normalization of compact convex bodies along a unit direction, affine normalization reduction
preserving halfspace volume ratios, and the concrete non-degenerate 2D normalized witness
`[-1/2, 1/2]^2 ⊂ EuclideanSpace ℝ (Fin 2)`.

## Main declarations (inside `Papers.arxiv_2410_12072`)

- **Normalized convex bodies**: `IsNormalizedBody`, `isNormalizedBody_def`,
  `isNormalizedBody_iff`, projections (`convex`, `isCompact`, `norm_eq_one`,
  `barycenter_eq_zero`, `volumeReal_eq_one`, `sectionVol_le_one`, `exists_sectionVol_eq_one`), and
  derived properties (`ne_zero`, `volumeReal_pos`, `nonempty`, `isBounded`, `isClosed`,
  `measurableSet`, `sectionRad_le_one`, `exists_mem_Icc_sectionVol_eq_one`,
  `exists_sectionRad_eq_one`, `zero_mem_Ioo_support`, `supportMin_lt_zero`, `zero_lt_supportMax`,
  `supportMin_lt_supportMax`, `volumeReal_halfspace_nonneg_eq`, `volumeReal_halfspace_nonpos_eq`,
  `volumeReal_halfspace_add_halfspace_eq_one`).
- **Affine normalization reduction**: `halfspace_volume_real_vadd`,
  `halfspace_volume_real_smul_of_pos`,
  `halfspace_volume_real_stretchAlongAxis_of_pos`,
  `exists_affineEquiv_isNormalizedBody`.
- **Concrete 2D normalized witness**: `e₀Two`, `e₀Two_def`, `e₀Two_apply`,
  `norm_e₀Two`, `inner_e₀Two`, `symmHalfCube2`, `symmHalfCube2_def`,
  `mem_symmHalfCube2_iff`, `isConvexBody_symmHalfCube2`,
  `convex_symmHalfCube2`, `isCompact_symmHalfCube2`, `neg_symmHalfCube2`,
  `barycenter_symmHalfCube2`, `volumeReal_symmHalfCube2`,
  `supportMin_symmHalfCube2`, `supportMax_symmHalfCube2`,
  `sectionVol_symmHalfCube2_of_mem`, `sectionVol_symmHalfCube2_le_one`,
  `sectionVol_symmHalfCube2_zero`, `sectionRad_symmHalfCube2_of_mem`,
  `isNormalizedBody_symmHalfCube2`, `volumeReal_halfspace_symmHalfCube2`.

## Source correspondence

`main.tex`, Section 2 (`arXiv:2410.12072`):
- Normalization hypotheses (H1)–(H4) (lines 171–177): `IsNormalizedBody`.
- Affine bijection reduction (lines 178–184): `exists_affineEquiv_isNormalizedBody`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_12072

open Convex MeasureTheory Set
open scoped Pointwise RealInnerProductSpace

/-! ### 1. Normalized convex bodies -/

section NormalizedBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A compact convex body `K ⊆ E` is normalized along `e : E` if `‖e‖ = 1`, its barycenter
is `0`, `volume.real K = 1`, every hyperplane slice orthogonal to `e` has `(n - 1)`-dimensional
volume at most `1`, and some slice attains volume `1`. -/
def IsNormalizedBody (e : E) (K : Set E) : Prop :=
  Convex ℝ K ∧
    IsCompact K ∧
    ‖e‖ = 1 ∧
    barycenter K = 0 ∧
    volume.real K = 1 ∧
    (∀ x : ℝ, sectionVol e K x ≤ 1) ∧
    (∃ x₁ : ℝ, sectionVol e K x₁ = 1)

/-- Definitional unfolding lemma for `IsNormalizedBody`. -/
theorem isNormalizedBody_def (e : E) (K : Set E) :
    IsNormalizedBody e K =
      (Convex ℝ K ∧
        IsCompact K ∧
        ‖e‖ = 1 ∧
        barycenter K = 0 ∧
        volume.real K = 1 ∧
        (∀ x : ℝ, sectionVol e K x ≤ 1) ∧
        (∃ x₁ : ℝ, sectionVol e K x₁ = 1)) := rfl

/-- Equivalence characterization for `IsNormalizedBody`. -/
@[simp, grind =]
theorem isNormalizedBody_iff {e : E} {K : Set E} :
    IsNormalizedBody e K ↔
      Convex ℝ K ∧
        IsCompact K ∧
        ‖e‖ = 1 ∧
        barycenter K = 0 ∧
        volume.real K = 1 ∧
        (∀ x : ℝ, sectionVol e K x ≤ 1) ∧
        (∃ x₁ : ℝ, sectionVol e K x₁ = 1) := Iff.rfl

/-- A normalized body is convex. -/
theorem IsNormalizedBody.convex {e : E} {K : Set E} (hK : IsNormalizedBody e K) : Convex ℝ K :=
  hK.1

/-- A normalized body is compact. -/
theorem IsNormalizedBody.isCompact {e : E} {K : Set E} (hK : IsNormalizedBody e K) :
    IsCompact K :=
  hK.2.1

/-- The normalization direction of a normalized body has unit norm. -/
theorem IsNormalizedBody.norm_eq_one {e : E} {K : Set E} (hK : IsNormalizedBody e K) : ‖e‖ = 1 :=
  hK.2.2.1

/-- A normalized body has barycenter at the origin. -/
theorem IsNormalizedBody.barycenter_eq_zero {e : E} {K : Set E} (hK : IsNormalizedBody e K) :
    barycenter K = 0 :=
  hK.2.2.2.1

/-- A normalized body has unit real Lebesgue volume. -/
theorem IsNormalizedBody.volumeReal_eq_one {e : E} {K : Set E} (hK : IsNormalizedBody e K) :
    volume.real K = 1 :=
  hK.2.2.2.2.1

/-- Every orthogonal hyperplane slice of a normalized body has volume at most `1`. -/
theorem IsNormalizedBody.sectionVol_le_one {e : E} {K : Set E} (hK : IsNormalizedBody e K)
    (x : ℝ) : sectionVol e K x ≤ 1 :=
  hK.2.2.2.2.2.1 x

/-- Some orthogonal hyperplane slice of a normalized body has volume `1`. -/
theorem IsNormalizedBody.exists_sectionVol_eq_one {e : E} {K : Set E}
    (hK : IsNormalizedBody e K) : ∃ x₁ : ℝ, sectionVol e K x₁ = 1 :=
  hK.2.2.2.2.2.2

/-- The normalization direction of a normalized body is nonzero. -/
theorem IsNormalizedBody.ne_zero {e : E} {K : Set E} (hK : IsNormalizedBody e K) : e ≠ 0 :=
  norm_ne_zero_iff.mp (hK.norm_eq_one ▸ one_ne_zero)

/-- A normalized body has strictly positive real Lebesgue volume. -/
theorem IsNormalizedBody.volumeReal_pos {e : E} {K : Set E} (hK : IsNormalizedBody e K) :
    0 < volume.real K :=
  hK.volumeReal_eq_one ▸ zero_lt_one

/-- A normalized body is nonempty. -/
theorem IsNormalizedBody.nonempty {e : E} {K : Set E} (hK : IsNormalizedBody e K) : K.Nonempty := by
  by_contra hemp
  rw [not_nonempty_iff_eq_empty] at hemp
  have h0 : volume.real K = 0 := by simp [hemp]
  linarith [hK.volumeReal_eq_one]

/-- A normalized body is bounded. -/
theorem IsNormalizedBody.isBounded {e : E} {K : Set E} (hK : IsNormalizedBody e K) :
    Bornology.IsBounded K :=
  hK.isCompact.isBounded

/-- A normalized body is closed. -/
theorem IsNormalizedBody.isClosed {e : E} {K : Set E} (hK : IsNormalizedBody e K) : IsClosed K :=
  hK.isCompact.isClosed

/-- A normalized body is Borel measurable. -/
theorem IsNormalizedBody.measurableSet {e : E} {K : Set E} (hK : IsNormalizedBody e K) :
    MeasurableSet K :=
  hK.isClosed.measurableSet

/-- Every section radius of a normalized body is at most `1`. -/
theorem IsNormalizedBody.sectionRad_le_one {e : E} {K : Set E} (hK : IsNormalizedBody e K)
    (x : ℝ) : sectionRad e K x ≤ 1 := by
  rw [sectionRad_def]
  exact Real.rpow_le_one (sectionVol_nonneg e K x) (hK.sectionVol_le_one x) (by positivity)

/-- Some height in `[supportMin e K, supportMax e K]` attains slice volume `1`. -/
theorem IsNormalizedBody.exists_mem_Icc_sectionVol_eq_one {e : E} {K : Set E}
    (hK : IsNormalizedBody e K) :
    ∃ x₁ ∈ Icc (supportMin e K) (supportMax e K), sectionVol e K x₁ = 1 := by
  obtain ⟨x₁, hx₁⟩ := hK.exists_sectionVol_eq_one
  refine ⟨x₁, ?_, hx₁⟩
  by_contra hnot
  have h0 := sectionVol_eq_zero_of_notMem_Icc hK.isBounded hK.norm_eq_one hnot
  linarith

/-- Some height in `[supportMin e K, supportMax e K]` attains section radius `1`. -/
theorem IsNormalizedBody.exists_sectionRad_eq_one {e : E} {K : Set E}
    (hK : IsNormalizedBody e K) :
    ∃ x₁ ∈ Icc (supportMin e K) (supportMax e K), sectionRad e K x₁ = 1 := by
  obtain ⟨x₁, hx₁_mem, hx₁⟩ := hK.exists_mem_Icc_sectionVol_eq_one
  exact ⟨x₁, hx₁_mem, by rw [sectionRad_def, hx₁, Real.one_rpow]⟩

/-- `0` lies strictly between `supportMin e K` and `supportMax e K` for a normalized body. -/
theorem IsNormalizedBody.zero_mem_Ioo_support {e : E} {K : Set E}
    (hK : IsNormalizedBody e K) : (0 : ℝ) ∈ Ioo (supportMin e K) (supportMax e K) :=
  zero_mem_Ioo_support_of_barycenter_eq_zero hK.isCompact hK.volumeReal_pos hK.barycenter_eq_zero
    hK.norm_eq_one

/-- For a normalized body, `supportMin e K < 0`. -/
theorem IsNormalizedBody.supportMin_lt_zero {e : E} {K : Set E} (hK : IsNormalizedBody e K) :
    supportMin e K < 0 :=
  hK.zero_mem_Ioo_support.1

/-- For a normalized body, `0 < supportMax e K`. -/
theorem IsNormalizedBody.zero_lt_supportMax {e : E} {K : Set E} (hK : IsNormalizedBody e K) :
    0 < supportMax e K :=
  hK.zero_mem_Ioo_support.2

/-- For a normalized body, `supportMin e K < supportMax e K`. -/
theorem IsNormalizedBody.supportMin_lt_supportMax {e : E} {K : Set E}
    (hK : IsNormalizedBody e K) : supportMin e K < supportMax e K :=
  hK.supportMin_lt_zero.trans hK.zero_lt_supportMax

/-- The volume of the nonnegative halfspace `{x ∈ K | 0 ≤ ⟪e, x⟫}` equals the integral of
`sectionVol e K` over `[0, supportMax e K]`. -/
theorem IsNormalizedBody.volumeReal_halfspace_nonneg_eq {e : E} {K : Set E}
    (hK : IsNormalizedBody e K) :
    volume.real {x ∈ K | 0 ≤ ⟪e, x⟫} =
      ∫ x in Icc (0 : ℝ) (supportMax e K), sectionVol e K x := by
  rw [← setIntegral_Ici_sectionVol_eq_Icc hK.isCompact hK.norm_eq_one,
    setIntegral_sectionVol_eq hK.isCompact hK.norm_eq_one measurableSet_Ici]
  rfl

/-- The volume of the nonpositive halfspace `{x ∈ K | ⟪e, x⟫ ≤ 0}` equals the integral of
`sectionVol e K` over `[supportMin e K, 0]`. -/
theorem IsNormalizedBody.volumeReal_halfspace_nonpos_eq {e : E} {K : Set E}
    (hK : IsNormalizedBody e K) :
    volume.real {x ∈ K | ⟪e, x⟫ ≤ 0} =
      ∫ x in Icc (supportMin e K) (0 : ℝ), sectionVol e K x := by
  rw [← setIntegral_Iic_sectionVol_eq_Icc hK.isCompact hK.norm_eq_one,
    setIntegral_sectionVol_eq hK.isCompact hK.norm_eq_one measurableSet_Iic]
  rfl

/-- The real volumes of the two closed halfspaces of a normalized body sum to `1`. -/
theorem IsNormalizedBody.volumeReal_halfspace_add_halfspace_eq_one {e : E} {K : Set E}
    (hK : IsNormalizedBody e K) :
    volume.real {x ∈ K | ⟪e, x⟫ ≤ 0} + volume.real {x ∈ K | 0 ≤ ⟪e, x⟫} = 1 := by
  have hint := integrable_sectionVol hK.isCompact hK.norm_eq_one
  have hsplit : ∫ x, sectionVol e K x =
      (∫ x in Iic (0 : ℝ), sectionVol e K x) + ∫ x in Ici (0 : ℝ), sectionVol e K x := by
    rw [integral_Ici_eq_integral_Ioi,
      ← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint.integrableOn hint.integrableOn,
      Iic_union_Ioi, setIntegral_univ]
  rw [setIntegral_Iic_sectionVol_eq_Icc hK.isCompact hK.norm_eq_one,
    setIntegral_Ici_sectionVol_eq_Icc hK.isCompact hK.norm_eq_one,
    ← hK.volumeReal_halfspace_nonpos_eq, ← hK.volumeReal_halfspace_nonneg_eq] at hsplit
  rw [← hsplit, integral_sectionVol_eq hK.isCompact hK.norm_eq_one, hK.volumeReal_eq_one]

end NormalizedBody

/-! ### 2. Affine normalization reduction -/

section AffineNormalization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Translating a set `S` by `a` shifts the halfspace condition `0 ≤ ⟪v, x⟫` to
`0 ≤ ⟪v, x + a⟫` without changing real Lebesgue volume. -/
theorem halfspace_volume_real_vadd (a v : E) (S : Set E) :
    volume.real {x ∈ a +ᵥ S | 0 ≤ ⟪v, x⟫} = volume.real {x ∈ S | 0 ≤ ⟪v, x + a⟫} := by
  have hset : {x ∈ a +ᵥ S | 0 ≤ ⟪v, x⟫} = a +ᵥ {x ∈ S | 0 ≤ ⟪v, x + a⟫} := by
    ext y
    simp only [mem_ofPred_eq, mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨⟨x, hxS, rfl⟩, hinner⟩
      exact ⟨x, ⟨hxS, by rwa [add_comm x a]⟩, rfl⟩
    · rintro ⟨x, ⟨hxS, hinner⟩, rfl⟩
      exact ⟨⟨x, hxS, rfl⟩, by rwa [add_comm a x]⟩
  rw [hset]
  simp [Measure.real]

/-- Positively scaling a set `S` by `r > 0` scales the halfspace volume by `r ^ finrank ℝ E`. -/
theorem halfspace_volume_real_smul_of_pos {r : ℝ} (hr : 0 < r) (v : E) (S : Set E) :
    volume.real {x ∈ r • S | 0 ≤ ⟪v, x⟫} =
      r ^ Module.finrank ℝ E * volume.real {x ∈ S | 0 ≤ ⟪v, x⟫} := by
  have hset : {x ∈ r • S | 0 ≤ ⟪v, x⟫} = r • {x ∈ S | 0 ≤ ⟪v, x⟫} := by
    ext y
    simp only [mem_ofPred_eq, mem_smul_set]
    constructor
    · rintro ⟨⟨x, hxS, rfl⟩, hinner⟩
      rw [inner_smul_right] at hinner
      exact ⟨x, ⟨hxS, nonneg_of_mul_nonneg_right hinner hr⟩, rfl⟩
    · rintro ⟨x, ⟨hxS, hinner⟩, rfl⟩
      exact ⟨⟨x, hxS, rfl⟩, by rw [inner_smul_right]; exact mul_nonneg hr.le hinner⟩
  rw [hset, volumeReal_smul_nonneg hr.le]

/-- Positively stretching `S` along a unit vector `e` by `α > 0` scales the halfspace volume along
`e` by `α`. -/
theorem halfspace_volume_real_stretchAlongAxis_of_pos {e : E} (he : ‖e‖ = 1) {α : ℝ}
    (hα : 0 < α) (S : Set E) :
    volume.real {x ∈ stretchAlongAxis e he α hα.ne' '' S | 0 ≤ ⟪e, x⟫} =
      α * volume.real {x ∈ S | 0 ≤ ⟪e, x⟫} := by
  have hset : {x ∈ stretchAlongAxis e he α hα.ne' '' S | 0 ≤ ⟪e, x⟫} =
      stretchAlongAxis e he α hα.ne' '' {x ∈ S | 0 ≤ ⟪e, x⟫} := by
    ext y
    simp only [mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨⟨x, hxS, rfl⟩, hinner⟩
      rw [inner_stretchAlongAxis] at hinner
      exact ⟨x, ⟨hxS, nonneg_of_mul_nonneg_right hinner hα⟩, rfl⟩
    · rintro ⟨x, ⟨hxS, hinner⟩, rfl⟩
      refine ⟨⟨x, hxS, rfl⟩, ?_⟩
      rw [inner_stretchAlongAxis]
      exact mul_nonneg hα.le hinner
  rw [hset, volume_real_image_stretchAlongAxis, abs_of_pos hα]

/-- Every compact convex body `K ⊆ E` of positive volume in dimension `n ≥ 2`, together with a
nonzero vector `v`, admits an affine equivalence `f : E ≃ᵃ[ℝ] E` such that `f '' K` is normalized
along `e := ‖v‖⁻¹ • v` and preserves the halfspace volume fraction
`volume.real {x ∈ f '' K | 0 ≤ ⟪e, x⟫} =
volume.real {x ∈ K | 0 ≤ ⟪v, x - barycenter K⟫} / volume.real K`. -/
theorem exists_affineEquiv_isNormalizedBody {K : Set E} (hd : 2 ≤ Module.finrank ℝ E)
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hK_vol : 0 < volume.real K)
    {v : E} (hv : v ≠ 0) :
    let e : E := ‖v‖⁻¹ • v
    ∃ f : E ≃ᵃ[ℝ] E, IsNormalizedBody e (f '' K) ∧
      volume.real {x ∈ f '' K | 0 ≤ ⟪e, x⟫} =
        volume.real {x ∈ K | 0 ≤ ⟪v, x - barycenter K⟫} / volume.real K := by
  intro e
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have he : ‖e‖ = 1 := by
    simp only [e, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
      inv_mul_cancel₀ hv_pos.ne']
  have hK_int_id : IntegrableOn (fun x : E ↦ x) K :=
    continuous_id.continuousOn.integrableOn_compact hK_comp
  -- Step 1: translate the barycenter to `0`.
  let f₁ : E ≃ᵃ[ℝ] E := AffineEquiv.vaddConst ℝ (-barycenter K)
  let K₁ : Set E := f₁ '' K
  have hK₁_eq : K₁ = (-barycenter K) +ᵥ K := by
    ext y
    simp only [K₁, f₁, mem_image, AffineEquiv.vaddConst_apply, vadd_eq_add, mem_vadd_set]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by rw [← h, add_comm]⟩,
      fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by rw [← h, add_comm]⟩⟩
  have hK₁_conv : Convex ℝ K₁ := hK₁_eq ▸ hK_conv.vadd (-barycenter K)
  have hK₁_comp : IsCompact K₁ := hK₁_eq ▸ hK_comp.vadd (-barycenter K)
  have hK₁_vol_eq : volume.real K₁ = volume.real K := by simp [hK₁_eq, Measure.real]
  have hK₁_vol : 0 < volume.real K₁ := hK₁_vol_eq ▸ hK_vol
  have hK₁_bar : barycenter K₁ = 0 := hK₁_eq ▸ barycenter_vadd_neg_barycenter hK_vol hK_int_id
  have hhalf_K₁ : volume.real {x ∈ K₁ | 0 ≤ ⟪e, x⟫} =
      volume.real {x ∈ K | 0 ≤ ⟪v, x - barycenter K⟫} := by
    rw [hK₁_eq, halfspace_volume_real_vadd]
    congr 1; ext x
    simp only [mem_ofPred_eq, e, inner_smul_left, conj_trivial, ← sub_eq_add_neg]
    exact and_congr_right fun _ ↦
      ⟨fun h ↦ nonneg_of_mul_nonneg_right h (inv_pos.mpr hv_pos),
       fun h ↦ mul_nonneg (inv_nonneg.mpr hv_pos.le) h⟩
  -- Step 2: isotropically rescale so the maximum slice volume along `e` equals `1`.
  obtain ⟨x₁, -, hx₁_max⟩ := exists_isMaxOn_univ_sectionVol hK₁_conv hK₁_comp he
  let M : ℝ := sectionVol e K₁ x₁
  have hM_pos : 0 < M := by
    by_contra hle
    push Not at hle
    have hzero : ∀ x : ℝ, sectionVol e K₁ x = 0 := fun x ↦
      le_antisymm ((hx₁_max (mem_univ x)).trans hle) (sectionVol_nonneg e K₁ x)
    have hvol0 : volume.real K₁ = 0 := by
      rw [← integral_sectionVol_eq hK₁_comp he]
      simp [hzero]
    linarith
  let n : ℕ := Module.finrank ℝ E
  have hn1 : n - 1 ≠ 0 := by dsimp only [n]; omega
  let r : ℝ := (M ^ ((n - 1 : ℕ) : ℝ)⁻¹)⁻¹
  have hr : 0 < r := inv_pos.mpr (Real.rpow_pos_of_pos hM_pos _)
  have hr_pow : |r| ^ (n - 1) * M = 1 := by
    rw [abs_of_pos hr]
    have hpow : r ^ (n - 1) = M⁻¹ := by
      dsimp only [r]
      rw [inv_pow, Real.rpow_inv_natCast_pow hM_pos.le hn1]
    rw [hpow, inv_mul_cancel₀ hM_pos.ne']
  let f₂ : E ≃ᵃ[ℝ] E := (LinearEquiv.smulOfNeZero ℝ E r hr.ne').toAffineEquiv
  let K₂ : Set E := f₂ '' K₁
  have hK₂_eq : K₂ = r • K₁ := by
    ext y
    simp [K₂, f₂, mem_smul_set]
  have hK₂_conv : Convex ℝ K₂ := hK₂_eq ▸ hK₁_conv.smul r
  have hK₂_comp : IsCompact K₂ := hK₂_eq ▸ hK₁_comp.smul r
  have hK₂_vol_eq : volume.real K₂ = r ^ n * volume.real K₁ := by
    rw [hK₂_eq, volumeReal_smul_nonneg hr.le]
  have hK₂_vol : 0 < volume.real K₂ := by rw [hK₂_vol_eq]; positivity
  have hK₂_bar : barycenter K₂ = 0 := by
    rw [hK₂_eq, barycenter_smul hr.ne', hK₁_bar, smul_zero]
  have hK₂_sec_le : ∀ x : ℝ, sectionVol e K₂ x ≤ 1 := fun x ↦ by
    rw [hK₂_eq, sectionVol_smul he hr.ne']
    calc |r| ^ (n - 1) * sectionVol e K₁ (r⁻¹ * x)
        ≤ |r| ^ (n - 1) * M :=
          mul_le_mul_of_nonneg_left (hx₁_max (mem_univ _)) (by positivity)
      _ = 1 := hr_pow
  have hK₂_sec_att : sectionVol e K₂ (r * x₁) = 1 := by
    rw [hK₂_eq, sectionVol_smul he hr.ne', ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
    exact hr_pow
  have hhalf_K₂ : volume.real {x ∈ K₂ | 0 ≤ ⟪e, x⟫} =
      r ^ n * volume.real {x ∈ K₁ | 0 ≤ ⟪e, x⟫} := by
    rw [hK₂_eq, halfspace_volume_real_smul_of_pos hr]
  -- Step 3: stretch along `e` by `α = (volume.real K₂)⁻¹` so `volume.real K₃ = 1`.
  let α : ℝ := (volume.real K₂)⁻¹
  have hα : 0 < α := inv_pos.mpr hK₂_vol
  let f₃ : E ≃ᵃ[ℝ] E := (stretchAlongAxis e he α hα.ne').toAffineEquiv
  let K₃ : Set E := f₃ '' K₂
  have hK₃_eq : K₃ = stretchAlongAxis e he α hα.ne' '' K₂ := rfl
  let f : E ≃ᵃ[ℝ] E := (f₁.trans f₂).trans f₃
  have hf_img : f '' K = K₃ := by
    ext y
    simp only [f, K₃, K₂, K₁, AffineEquiv.trans_apply, mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨f₂ (f₁ x), ⟨f₁ x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨w, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  refine ⟨f, ?_, ?_⟩
  · rw [hf_img, isNormalizedBody_iff]
    refine ⟨?_, ?_, he, ?_, ?_, ?_, ?_⟩
    · exact hK₂_conv.linear_image (stretchAlongAxis e he α hα.ne').toLinearMap
    · exact hK₂_comp.image (continuous_stretchAlongAxis e he α hα.ne')
    · rw [hK₃_eq, barycenter_image_stretchAlongAxis, hK₂_bar, map_zero]
    · rw [hK₃_eq, volume_real_image_stretchAlongAxis, abs_of_pos hα]
      exact inv_mul_cancel₀ hK₂_vol.ne'
    · intro x
      rw [hK₃_eq, sectionVol_image_stretchAlongAxis]
      exact hK₂_sec_le (α⁻¹ * x)
    · refine ⟨α * (r * x₁), ?_⟩
      rw [hK₃_eq, sectionVol_image_stretchAlongAxis, ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
      exact hK₂_sec_att
  · rw [hf_img, hK₃_eq, halfspace_volume_real_stretchAlongAxis_of_pos he hα]
    dsimp only [α]
    rw [hhalf_K₂, hK₂_vol_eq, hhalf_K₁, hK₁_vol_eq]
    have hrn : r ^ n ≠ 0 := pow_ne_zero n hr.ne'
    field_simp [hrn, hK_vol.ne']

end AffineNormalization

/-! ### 3. Concrete 2D normalized witness `[-1/2, 1/2]^2` -/

section Witness

/-- The first standard coordinate unit vector in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def e₀Two : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

/-- Definitional unfolding lemma for `e₀Two`. -/
theorem e₀Two_def : e₀Two = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := rfl

/-- Coordinate evaluation of `e₀Two`. -/
@[simp, grind =]
theorem e₀Two_apply (i : Fin 2) : e₀Two i = if i = 0 then 1 else 0 := by
  rw [e₀Two_def, PiLp.single_apply]

/-- `e₀Two` is a unit vector. -/
theorem norm_e₀Two : ‖e₀Two‖ = 1 := by
  rw [e₀Two_def]
  exact EuclideanSpace.orthonormal_single.1 0

/-- Inner product with `e₀Two` extracts the `0`-th coordinate. -/
@[simp, grind =]
theorem inner_e₀Two (x : EuclideanSpace ℝ (Fin 2)) : ⟪e₀Two, x⟫ = x 0 := by
  rw [e₀Two_def, EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]

/-- The symmetric unit-volume 2-cube `[-1/2, 1/2]^2` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def symmHalfCube2 : Set (EuclideanSpace ℝ (Fin 2)) := (1 / 2 : ℝ) • symmUnitCube 2

/-- Definitional unfolding lemma for `symmHalfCube2`. -/
theorem symmHalfCube2_def : symmHalfCube2 = (1 / 2 : ℝ) • symmUnitCube 2 := rfl

/-- Coordinate characterization of `symmHalfCube2`. -/
@[simp, grind =]
theorem mem_symmHalfCube2_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ symmHalfCube2 ↔ ∀ i : Fin 2, |x i| ≤ 1 / 2 := by
  rw [symmHalfCube2_def, mem_smul_set]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    have h := mem_symmUnitCube_iff.mp hy i
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith
  · intro hx
    refine ⟨(2 : ℝ) • x, mem_symmUnitCube_iff.mpr fun i ↦ ?_, by rw [smul_smul]; norm_num⟩
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [hx i]

/-- `symmHalfCube2` is a full-dimensional convex body. -/
theorem isConvexBody_symmHalfCube2 : IsConvexBody symmHalfCube2 := by
  rw [symmHalfCube2_def]
  exact (isConvexBody_symmUnitCube 2).smul (by norm_num)

/-- `symmHalfCube2` is convex. -/
theorem convex_symmHalfCube2 : Convex ℝ symmHalfCube2 :=
  isConvexBody_symmHalfCube2.convex

/-- `symmHalfCube2` is compact. -/
theorem isCompact_symmHalfCube2 : IsCompact symmHalfCube2 :=
  isConvexBody_symmHalfCube2.isCompact

/-- `symmHalfCube2` is symmetric about the origin. -/
theorem neg_symmHalfCube2 : -symmHalfCube2 = symmHalfCube2 := by
  ext x
  simp [mem_symmHalfCube2_iff]

/-- The barycenter of `symmHalfCube2` is `0`. -/
theorem barycenter_symmHalfCube2 : barycenter symmHalfCube2 = 0 :=
  barycenter_eq_zero_of_neg_eq neg_symmHalfCube2

/-- The real volume of `symmHalfCube2` is `1`. -/
theorem volumeReal_symmHalfCube2 : volume.real symmHalfCube2 = 1 := by
  rw [symmHalfCube2_def, volumeReal_smul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    volumeReal_symmUnitCube 2, finrank_euclideanSpace_fin]
  norm_num

private theorem image_inner_e₀Two_symmHalfCube2 :
    (fun x ↦ ⟪e₀Two, x⟫) '' symmHalfCube2 = Icc (-1 / 2 : ℝ) (1 / 2) := by
  ext t
  simp only [mem_image, inner_e₀Two, mem_symmHalfCube2_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h0 := abs_le.mp (hx 0)
    exact ⟨by linarith [h0.1], h0.2⟩
  · intro ht
    refine ⟨EuclideanSpace.single (0 : Fin 2) t, fun i ↦ ?_, by simp⟩
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.single_apply, ↓reduceIte, abs_le]
      exact ⟨by linarith [ht.1], ht.2⟩
    · simp only [Fin.mk_one, Fin.isValue, PiLp.single_apply, Fin.one_eq_zero_iff]
      norm_num

/-- The lower support bound of `symmHalfCube2` along `e₀Two` is `-1 / 2`. -/
theorem supportMin_symmHalfCube2 : supportMin e₀Two symmHalfCube2 = -1 / 2 := by
  rw [supportMin_def, image_inner_e₀Two_symmHalfCube2, csInf_Icc (by norm_num)]

/-- The upper support bound of `symmHalfCube2` along `e₀Two` is `1 / 2`. -/
theorem supportMax_symmHalfCube2 : supportMax e₀Two symmHalfCube2 = 1 / 2 := by
  rw [supportMax_def, image_inner_e₀Two_symmHalfCube2, csSup_Icc (by norm_num)]

private noncomputable def orthogonalLineEquivTwo : ℝ ≃ₗᵢ[ℝ] (ℝ ∙ e₀Two)ᗮ where
  toFun t := ⟨EuclideanSpace.single (1 : Fin 2) t, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_e₀Two]
    simp⟩
  map_add' t₁ t₂ := by
    ext i
    simp [PiLp.single_apply]
    split_ifs <;> ring
  map_smul' c t := by
    ext i
    simp [PiLp.single_apply]
  invFun y := (y : EuclideanSpace ℝ (Fin 2)) 1
  left_inv t := by simp
  right_inv y := by
    ext i
    have hy0 : (y : EuclideanSpace ℝ (Fin 2)) 0 = 0 := by
      simpa [inner_e₀Two] using
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
    fin_cases i
    · simp [hy0]
    · simp
  norm_map' t := by
    change ‖EuclideanSpace.single (1 : Fin 2) t‖ = ‖t‖
    exact PiLp.norm_single 2 (fun _ : Fin 2 ↦ ℝ) 1 t

private lemma coe_orthogonalLineEquivTwo_apply (t : ℝ) :
    (orthogonalLineEquivTwo t : EuclideanSpace ℝ (Fin 2)) =
      EuclideanSpace.single (1 : Fin 2) t := rfl

/-- Every hyperplane slice of `symmHalfCube2` along `e₀Two` at height
`x ∈ [-1/2, 1/2]` has length `1`. -/
theorem sectionVol_symmHalfCube2_of_mem {x : ℝ} (hx : x ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    sectionVol e₀Two symmHalfCube2 x = 1 := by
  have h0 (t : ℝ) : ((orthogonalLineEquivTwo t : EuclideanSpace ℝ (Fin 2)) + x • e₀Two) 0 = x := by
    simp [coe_orthogonalLineEquivTwo_apply]
  have h1 (t : ℝ) : ((orthogonalLineEquivTwo t : EuclideanSpace ℝ (Fin 2)) + x • e₀Two) 1 = t := by
    simp [coe_orthogonalLineEquivTwo_apply]
  have hpre : orthogonalLineEquivTwo ⁻¹' hyperplaneSlice e₀Two symmHalfCube2 x =
      Icc (-1 / 2 : ℝ) (1 / 2) := by
    ext t
    simp only [mem_preimage, mem_hyperplaneSlice_iff, mem_symmHalfCube2_iff]
    constructor
    · intro h
      have ht := abs_le.mp (h 1)
      rw [h1 t] at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · intro ht i
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · rw [h0 t, abs_le]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      · rw [h1 t, abs_le]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [sectionVol_def, Measure.real,
    ← orthogonalLineEquivTwo.measurePreserving.measure_preimage
      (isClosed_hyperplaneSlice isCompact_symmHalfCube2.isClosed x).measurableSet.nullMeasurableSet,
    hpre, Real.volume_Icc]
  norm_num

/-- Every hyperplane slice of `symmHalfCube2` along `e₀Two` has volume at most `1`. -/
theorem sectionVol_symmHalfCube2_le_one (x : ℝ) :
    sectionVol e₀Two symmHalfCube2 x ≤ 1 := by
  by_cases hx : x ∈ Icc (-1 / 2 : ℝ) (1 / 2)
  · rw [sectionVol_symmHalfCube2_of_mem hx]
  · have hx' : x ∉ Icc (supportMin e₀Two symmHalfCube2) (supportMax e₀Two symmHalfCube2) := by
      rwa [supportMin_symmHalfCube2, supportMax_symmHalfCube2]
    rw [sectionVol_eq_zero_of_notMem_Icc isConvexBody_symmHalfCube2.isBounded norm_e₀Two hx']
    norm_num

/-- The central hyperplane slice of `symmHalfCube2` along `e₀Two` has volume `1`. -/
theorem sectionVol_symmHalfCube2_zero :
    sectionVol e₀Two symmHalfCube2 0 = 1 :=
  sectionVol_symmHalfCube2_of_mem ⟨by norm_num, by norm_num⟩

/-- Every hyperplane slice of `symmHalfCube2` along `e₀Two` at height
`x ∈ [-1/2, 1/2]` has section radius `1`. -/
theorem sectionRad_symmHalfCube2_of_mem {x : ℝ} (hx : x ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    sectionRad e₀Two symmHalfCube2 x = 1 := by
  rw [sectionRad_def, sectionVol_symmHalfCube2_of_mem hx, Real.one_rpow]

/-- `symmHalfCube2` is a normalized convex body along `e₀Two`. -/
theorem isNormalizedBody_symmHalfCube2 : IsNormalizedBody e₀Two symmHalfCube2 := by
  rw [isNormalizedBody_iff]
  exact ⟨convex_symmHalfCube2, isCompact_symmHalfCube2, norm_e₀Two,
    barycenter_symmHalfCube2, volumeReal_symmHalfCube2, sectionVol_symmHalfCube2_le_one,
    ⟨0, sectionVol_symmHalfCube2_zero⟩⟩

/-- The positive halfspace `{x ∈ symmHalfCube2 | 0 ≤ ⟪e₀Two, x⟫}` has real volume `1 / 2`. -/
theorem volumeReal_halfspace_symmHalfCube2 :
    volume.real {x ∈ symmHalfCube2 | 0 ≤ ⟪e₀Two, x⟫} = 1 / 2 := by
  rw [isNormalizedBody_symmHalfCube2.volumeReal_halfspace_nonneg_eq, supportMax_symmHalfCube2]
  have hcongr : ∫ x in Icc (0 : ℝ) (1 / 2), sectionVol e₀Two symmHalfCube2 x =
      ∫ _ in Icc (0 : ℝ) (1 / 2), (1 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
    exact sectionVol_symmHalfCube2_of_mem ⟨by linarith [hx.1], hx.2⟩
  rw [hcongr, setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]
  norm_num

end Witness

end Papers.arxiv_2410_12072
