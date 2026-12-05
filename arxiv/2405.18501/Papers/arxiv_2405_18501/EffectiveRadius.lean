module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrii Arman, Andriy Bondarenko, Fedor
   Nazarov, Andriy Prymak, Danylo Radchenko, "Small volume bodies of constant width",
   arXiv:2405.18501 (v2), https://arxiv.org/abs/2405.18501 (DOI:
   https://doi.org/10.1093/imrn/rnaf020). Original paper copyright (c) 2024-2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.Symmetrization.Basic
public import Papers.arxiv_2405_18501.Construction

import PaperLib.Geometry.Convex.Tomography.ConstantWidthApprox
import PaperLib.Geometry.Symmetrization.DenseRounding
import Mathlib.Analysis.Convex.Intrinsic
import TauCeti.MeasureTheory.Measure.Lebesgue.Isodiametric

/-!
# Volume Radius, Isodiametric Equality, and Minimum Constant-Width Volume Radius

This module develops the effective-radius characterization of `ConvexBody.volumeRadius`, general
isodiametric and full-dimensionality theory for bodies of constant width (including the equality
characterization in `main.tex:153`), full-dimensionality and strict sub-ball volume of the
Arman–Bondarenko–Nazarov–Prymak–Radchenko constant-width body `ConvexBody.constWidthBody n` for
`n ≥ 2` (`main.tex:339`), and the Blaschke attainment and baseline bounds for the smallest effective
radius `ConvexBody.minConstantWidthVolumeRadius n` (`r_n`, `main.tex:155`).

## Main declarations

- `ConvexBody.volume_real_eq_volumeRadius_pow_mul_closedBall`,
  `ConvexBody.volumeRadius_eq_iff_volume_real_eq_closedBall`,
  `ConvexBody.volumeRadius_eq_iff_volume_real_eq_smul_closedBall`,
  `ConvexBody.volumeRadius_le_iff_volume_real_le`,
  `ConvexBody.volumeRadius_lt_iff_volume_real_lt`: effective-radius characterizations of
  `ConvexBody.volumeRadius` in positive dimension (`main.tex:155`).
- `ConvexBody.diam_eq_of_hasConstantWidth`,
  `ConvexBody.interior_nonempty_of_hasConstantWidth_pos`,
  `ConvexBody.isConvexBody_of_hasConstantWidth_pos`,
  `ConvexBody.volumeRadius_pos_of_hasConstantWidth_pos`: diameter identity and full-dimensionality /
  positive volume radius for positive constant width.
- `ConvexBody.volume_real_le_closedBall_of_hasConstantWidth`,
  `ConvexBody.volumeRadius_le_half_of_hasConstantWidth`,
  `ConvexBody.volumeRadius_le_one_of_hasConstantWidth_two`,
  `ConvexBody.volume_real_eq_closedBall_iff_exists_eq_of_hasConstantWidth_two`,
  `ConvexBody.volumeRadius_eq_one_iff_exists_eq_closedBall_of_hasConstantWidth_two`,
  `ConvexBody.volumeRadius_lt_one_of_hasConstantWidth_two_of_ne_closedBall`: isodiametric upper
  bound and closed-ball equality/strictness characterizations (`main.tex:153, 339`).
- `ConvexBody.closedBall_two_sub_sqrt_two_subset_constWidthBody`,
  `ConvexBody.isConvexBody_constWidthSet`,
  `ConvexBody.volumeRadius_constWidthBody_lt_one`: inner ball containment, full-dimensionality of
  `EuclideanSpace.constWidthSet n`, and strict sub-ball volume radius
  `(constWidthBody n).volumeRadius < 1` for `n ≥ 2` (`main.tex:339`).
- `ConvexBody.minConstantWidthVolumeRadius`, `ConvexBody.minConstantWidthVolumeRadius_def`,
  `ConvexBody.bddBelow_image_volumeRadius_hasConstantWidth_two`,
  `ConvexBody.nonempty_setOf_hasConstantWidth_two`,
  `ConvexBody.minConstantWidthVolumeRadius_le_of_hasConstantWidth`,
  `ConvexBody.minConstantWidthVolumeRadius_le_constWidthBody`,
  `ConvexBody.isLeast_minConstantWidthVolumeRadius`,
  `ConvexBody.minConstantWidthVolumeRadius_pos`,
  `ConvexBody.minConstantWidthVolumeRadius_le_one`,
  `ConvexBody.minConstantWidthVolumeRadius_lt_one`,
  `ConvexBody.minConstantWidthVolumeRadius_one`: smallest effective radius `r_n` of
  constant-width-`2` bodies in `ℝⁿ`, Blaschke attainment, `0 < r_n ≤ 1`, strict bound `r_n < 1` for
  `n ≥ 2`, and the `n = 1` sharpness witness `r₁ = 1` (`main.tex:155`).

## Source correspondence

Source: `main.tex`.

- Introduction (`main.tex:153`): `ConvexBody.diam_eq_of_hasConstantWidth`,
  `ConvexBody.volumeRadius_le_one_of_hasConstantWidth_two`,
  `ConvexBody.volumeRadius_eq_one_iff_exists_eq_closedBall_of_hasConstantWidth_two`,
  `ConvexBody.volumeRadius_lt_one_of_hasConstantWidth_two_of_ne_closedBall`.
- Introduction (`main.tex:155`): `ConvexBody.volumeRadius_eq_iff_volume_real_eq_smul_closedBall`,
  `ConvexBody.minConstantWidthVolumeRadius`, `ConvexBody.isLeast_minConstantWidthVolumeRadius`,
  `ConvexBody.minConstantWidthVolumeRadius_pos`,
  `ConvexBody.minConstantWidthVolumeRadius_le_one`.
- Section 3 (`main.tex:339`): `ConvexBody.closedBall_two_sub_sqrt_two_subset_constWidthBody`,
  `ConvexBody.isConvexBody_constWidthSet`, `ConvexBody.volumeRadius_constWidthBody_lt_one`,
  `ConvexBody.minConstantWidthVolumeRadius_lt_one`.
- Boundary sharpness (`n = 1`): `ConvexBody.minConstantWidthVolumeRadius_one`.
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2405_18501

namespace ConvexBody

/-! ### Effective-Radius Characterization of `ConvexBody.volumeRadius` -/

section ClosedBallVolumePos

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma volume_real_closedBall_zero_one_pos :
    0 < volume.real (Metric.closedBall (0 : E) 1) := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos
    (Metric.measure_closedBall_pos volume (0 : E) zero_lt_one).ne'
    Metric.isBounded_closedBall.measure_lt_top.ne

end ClosedBallVolumePos

section EffectiveRadius

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- In positive dimension, the real Lebesgue volume of a convex body `K` equals
`K.volumeRadius ^ Module.finrank ℝ E * volume.real (Metric.closedBall (0 : E) 1)`. -/
theorem volume_real_eq_volumeRadius_pow_mul_closedBall (K : ConvexBody E) :
    volume.real (K : Set E) =
      K.volumeRadius ^ Module.finrank ℝ E * volume.real (Metric.closedBall (0 : E) 1) := by
  have hd : Module.finrank ℝ E ≠ 0 := (Module.finrank_pos (R := ℝ) (M := E)).ne'
  have hvol_pos : 0 < volume.real (Metric.closedBall (0 : E) 1) :=
    volume_real_closedBall_zero_one_pos
  rw [K.volumeRadius_def,
    Real.rpow_inv_natCast_pow (div_nonneg measureReal_nonneg measureReal_nonneg) hd,
    div_mul_cancel₀ _ hvol_pos.ne']

/-- Effective-radius characterization (`main.tex:155`): `K.volumeRadius = r` if and only if
`0 ≤ r` and `K` has the same Lebesgue volume as `Metric.closedBall (0 : E) r`. -/
theorem volumeRadius_eq_iff_volume_real_eq_closedBall {K : ConvexBody E} {r : ℝ} :
    K.volumeRadius = r ↔
      0 ≤ r ∧ volume.real (K : Set E) = volume.real (Metric.closedBall (0 : E) r) := by
  have hd : Module.finrank ℝ E ≠ 0 := (Module.finrank_pos (R := ℝ) (M := E)).ne'
  have hvol_pos : 0 < volume.real (Metric.closedBall (0 : E) 1) :=
    volume_real_closedBall_zero_one_pos
  constructor
  · rintro rfl
    refine ⟨K.volumeRadius_nonneg, ?_⟩
    rw [volume_real_eq_volumeRadius_pow_mul_closedBall K,
      Measure.addHaar_real_closedBall' volume (0 : E) K.volumeRadius_nonneg]
  · rintro ⟨hr, hvol⟩
    rw [K.volumeRadius_def, hvol, Measure.addHaar_real_closedBall' volume (0 : E) hr,
      mul_div_cancel_right₀ _ hvol_pos.ne', Real.pow_rpow_inv_natCast hr hd]

/-- Effective-radius characterization in dilated-ball form (`main.tex:155`, `Vol(K) = Vol(r B^n)`):
`K.volumeRadius = r` if and only if `0 ≤ r` and
`volume.real (K : Set E) = volume.real (r • Metric.closedBall (0 : E) 1)`. -/
theorem volumeRadius_eq_iff_volume_real_eq_smul_closedBall {K : ConvexBody E} {r : ℝ} :
    K.volumeRadius = r ↔
      0 ≤ r ∧ volume.real (K : Set E) = volume.real (r • Metric.closedBall (0 : E) 1) := by
  rw [volumeRadius_eq_iff_volume_real_eq_closedBall]
  refine and_congr_right fun hr ↦ ?_
  rw [Measure.addHaar_real_closedBall' volume (0 : E) hr, Convex.volumeReal_smul_nonneg hr]

/-- Monotone volume comparison for `K.volumeRadius ≤ r` when `0 ≤ r`. -/
theorem volumeRadius_le_iff_volume_real_le {K : ConvexBody E} {r : ℝ} (hr : 0 ≤ r) :
    K.volumeRadius ≤ r ↔
      volume.real (K : Set E) ≤
        r ^ Module.finrank ℝ E * volume.real (Metric.closedBall (0 : E) 1) := by
  have hd : Module.finrank ℝ E ≠ 0 := (Module.finrank_pos (R := ℝ) (M := E)).ne'
  have hvol_pos : 0 < volume.real (Metric.closedBall (0 : E) 1) :=
    volume_real_closedBall_zero_one_pos
  rw [volume_real_eq_volumeRadius_pow_mul_closedBall K, mul_le_mul_iff_left₀ hvol_pos,
    pow_le_pow_iff_left₀ K.volumeRadius_nonneg hr hd]

/-- Strict volume comparison for `K.volumeRadius < r` when `0 ≤ r`. -/
theorem volumeRadius_lt_iff_volume_real_lt {K : ConvexBody E} {r : ℝ} (hr : 0 ≤ r) :
    K.volumeRadius < r ↔
      volume.real (K : Set E) <
        r ^ Module.finrank ℝ E * volume.real (Metric.closedBall (0 : E) 1) := by
  have hd : Module.finrank ℝ E ≠ 0 := (Module.finrank_pos (R := ℝ) (M := E)).ne'
  have hvol_pos : 0 < volume.real (Metric.closedBall (0 : E) 1) :=
    volume_real_closedBall_zero_one_pos
  rw [volume_real_eq_volumeRadius_pow_mul_closedBall K, mul_lt_mul_iff_left₀ hvol_pos,
    pow_lt_pow_iff_left₀ K.volumeRadius_nonneg hr hd]

end EffectiveRadius

/-! ### Constant-Width Diameter, Full-Dimensionality, and Isodiametric Bounds -/

section ConstantWidthNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

/-- In a nontrivial real normed space, the metric diameter of a convex body of constant width `w`
equals `w` (`main.tex:153`). -/
theorem diam_eq_of_hasConstantWidth {K : ConvexBody E} {w : ℝ} (hK : K.HasConstantWidth w) :
    Metric.diam (K : Set E) = w := by
  rw [K.diam_coe_eq_sSup_closedBall_width]
  have hw_nonneg : 0 ≤ w := hK.nonneg
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  obtain ⟨f₀, hf₀_norm, _⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)
  have hf₀_mem : f₀ ∈ Metric.closedBall (0 : StrongDual ℝ E) 1 :=
    mem_closedBall_zero_iff.mpr hf₀_norm.le
  have hne : (K.width '' Metric.closedBall (0 : StrongDual ℝ E) 1).Nonempty :=
    ⟨K.width f₀, f₀, hf₀_mem, rfl⟩
  refine le_antisymm (csSup_le hne ?_) ?_
  · rintro _ ⟨f, hf, rfl⟩
    by_cases hf0 : f = 0
    · simpa [hf0] using hw_nonneg
    · have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
      have hf_le : ‖f‖ ≤ 1 := mem_closedBall_zero_iff.mp hf
      let g : StrongDual ℝ E := ‖f‖⁻¹ • f
      have hg_norm : ‖g‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hf_pos.ne']
      have hf_eq : ‖f‖ • g = f := by
        simp [g, smul_smul, mul_inv_cancel₀ hf_pos.ne']
      have hw_g : K.width g = w := (ConvexBody.hasConstantWidth_iff.mp hK) g hg_norm
      have hwidth_f : K.width f = ‖f‖ * K.width g := by
        calc K.width f = K.width (‖f‖ • g) := by rw [hf_eq]
          _ = K.supportFun (‖f‖ • g) + K.supportFun (-(‖f‖ • g)) := K.width_def _
          _ = ‖f‖ * K.supportFun g + ‖f‖ * K.supportFun (-g) := by
            rw [show -(‖f‖ • g) = ‖f‖ • (-g) by simp, K.supportFun_smul_of_nonneg g hf_pos.le,
              K.supportFun_smul_of_nonneg (-g) hf_pos.le]
          _ = ‖f‖ * K.width g := by rw [K.width_def, mul_add]
      rw [hwidth_f, hw_g]
      exact mul_le_of_le_one_left hw_nonneg hf_le
  · have hbdd : BddAbove (K.width '' Metric.closedBall (0 : StrongDual ℝ E) 1) := by
      refine ⟨Metric.diam (K : Set E), ?_⟩
      rintro _ ⟨f, hf, rfl⟩
      have hf1 : ‖f‖ ≤ 1 := mem_closedBall_zero_iff.mp hf
      obtain ⟨y₁, hy₁⟩ := K.exists_mem_supportFace f
      obtain ⟨y₂, hy₂⟩ := K.exists_mem_supportFace (-f)
      obtain ⟨hy₁_mem, hfy₁⟩ := ConvexBody.mem_supportFace.mp hy₁
      obtain ⟨hy₂_mem, hfy₂⟩ := ConvexBody.mem_supportFace.mp hy₂
      rw [ConvexBody.width_def, ← hfy₁, ← hfy₂, neg_apply, ← sub_eq_add_neg, ← map_sub]
      calc f (y₁ - y₂) ≤ ‖f (y₁ - y₂)‖ := le_abs_self _
        _ ≤ ‖f‖ * ‖y₁ - y₂‖ := f.le_opNorm (y₁ - y₂)
        _ ≤ 1 * Metric.diam (K : Set E) := mul_le_mul hf1
            (by
              rw [← dist_eq_norm]
              exact Metric.dist_le_diam_of_mem K.isBounded hy₁_mem hy₂_mem)
            (norm_nonneg _) zero_le_one
        _ = Metric.diam (K : Set E) := one_mul _
    exact (ConvexBody.hasConstantWidth_iff.mp hK) f₀ hf₀_norm ▸ le_csSup hbdd ⟨f₀, hf₀_mem, rfl⟩

end ConstantWidthNormed

section ConstantWidthFullDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A convex body of strictly positive constant width in a finite-dimensional real inner product
space has nonempty interior. -/
theorem interior_nonempty_of_hasConstantWidth_pos {K : ConvexBody E} {w : ℝ}
    (hK : K.HasConstantWidth w) (hw : 0 < w) :
    (interior (K : Set E)).Nonempty := by
  rw [Convex.interior_nonempty_iff_affineSpan_eq_top K.convex]
  by_contra hspan
  have hspan_ne : (affineSpan ℝ (K : Set E) : Set E).Nonempty :=
    K.nonempty.mono (subset_affineSpan ℝ (K : Set E))
  let S : Submodule ℝ E := vectorSpan ℝ (K : Set E)
  have hdir_ne : S ≠ ⊤ := by
    intro htop
    apply hspan
    rwa [← AffineSubspace.direction_eq_top_iff_of_nonempty hspan_ne, direction_affineSpan]
  have horth_ne : Sᗮ ≠ ⊥ := by
    intro hbot
    apply hdir_ne
    rw [← S.orthogonal_orthogonal, hbot, Submodule.bot_orthogonal_eq_top]
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let u : E := ‖v‖⁻¹ • v
  have hu_mem : u ∈ Sᗮ := Sᗮ.smul_mem ‖v‖⁻¹ hv_mem
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  let f : StrongDual ℝ E := InnerProductSpace.toDual ℝ E u
  have hf_norm : ‖f‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, hu_norm]
  obtain ⟨x₀, hx₀⟩ := K.nonempty
  have hconst : ∀ x ∈ K, f x = f x₀ := by
    intro x hx
    have hx_sub : x - x₀ ∈ S := vsub_mem_vectorSpan ℝ hx hx₀
    have horth : ⟪x - x₀, u⟫_ℝ = 0 := (Submodule.mem_orthogonal S u).mp hu_mem (x - x₀) hx_sub
    have hfx : f x - f x₀ = 0 := by
      rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
        ← inner_sub_right, real_inner_comm]
      exact horth
    exact sub_eq_zero.mp hfx
  have hsup_pos : K.supportFun f = f x₀ :=
    le_antisymm (K.supportFun_le_iff.mpr fun x hx ↦ (hconst x hx).le)
      (K.apply_le_supportFun f hx₀)
  have hsup_neg : K.supportFun (-f) = -f x₀ :=
    le_antisymm
      (K.supportFun_le_iff.mpr fun x hx ↦ by
        rw [neg_apply, hconst x hx])
      (by simpa using K.apply_le_supportFun (-f) hx₀)
  have hw_zero : K.width f = 0 := by
    rw [ConvexBody.width_def, hsup_pos, hsup_neg, add_neg_cancel]
  have hw_eq : K.width f = w := (ConvexBody.hasConstantWidth_iff.mp hK) f hf_norm
  linarith

/-- A convex body of strictly positive constant width in a finite-dimensional real inner product
space is a full-dimensional convex body (`Convex.IsConvexBody`). -/
theorem isConvexBody_of_hasConstantWidth_pos {K : ConvexBody E} {w : ℝ}
    (hK : K.HasConstantWidth w) (hw : 0 < w) :
    Convex.IsConvexBody (K : Set E) :=
  ⟨K.convex, K.isCompact, interior_nonempty_of_hasConstantWidth_pos hK hw⟩

/-- A convex body of strictly positive constant width has strictly positive volume radius. -/
theorem volumeRadius_pos_of_hasConstantWidth_pos [MeasurableSpace E] [BorelSpace E]
    {K : ConvexBody E} {w : ℝ} (hK : K.HasConstantWidth w) (hw : 0 < w) :
    0 < K.volumeRadius := by
  have hbody : Convex.IsConvexBody (K : Set E) := isConvexBody_of_hasConstantWidth_pos hK hw
  have hvol_K : 0 < volume.real (K : Set E) := hbody.volumeReal_pos
  have hvol_B : 0 < volume.real (Metric.closedBall (0 : E) 1) :=
    volume_real_closedBall_zero_one_pos
  rw [K.volumeRadius_def]
  exact Real.rpow_pos_of_pos (div_pos hvol_K hvol_B) _

end ConstantWidthFullDim

section IsodiametricConstantWidth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **Isodiametric upper bound**: a convex body of constant width `w` has volume at most that of a
closed ball of radius `w / 2`. -/
theorem volume_real_le_closedBall_of_hasConstantWidth {K : ConvexBody E} {w : ℝ}
    (hK : K.HasConstantWidth w) :
    volume.real (K : Set E) ≤ volume.real (Metric.closedBall (0 : E) (w / 2)) := by
  have hdiam : Metric.diam (K : Set E) = w := diam_eq_of_hasConstantWidth hK
  have hle : volume (K : Set E) ≤ volume (Metric.closedBall (0 : E) (w / 2)) := by
    simpa [hdiam] using
      Measure.addHaar_le_addHaar_closedBall_diam_div_two volume K.isBounded (0 : E)
  exact ENNReal.toReal_mono Metric.isBounded_closedBall.measure_lt_top.ne hle

/-- **Isodiametric upper bound on volume radius**: a convex body of constant width `w` satisfies
`K.volumeRadius ≤ w / 2`. -/
theorem volumeRadius_le_half_of_hasConstantWidth {K : ConvexBody E} {w : ℝ}
    (hK : K.HasConstantWidth w) :
    K.volumeRadius ≤ w / 2 := by
  have hw_nonneg : 0 ≤ w := hK.nonneg
  have hhalf : 0 ≤ w / 2 := div_nonneg hw_nonneg zero_le_two
  rw [volumeRadius_le_iff_volume_real_le hhalf,
    ← Measure.addHaar_real_closedBall' volume (0 : E) hhalf]
  exact volume_real_le_closedBall_of_hasConstantWidth hK

/-- Every convex body of constant width `2` satisfies `K.volumeRadius ≤ 1` (`main.tex:153`). -/
theorem volumeRadius_le_one_of_hasConstantWidth_two {K : ConvexBody E}
    (hK : K.HasConstantWidth 2) :
    K.volumeRadius ≤ 1 := by
  simpa using volumeRadius_le_half_of_hasConstantWidth hK

/-- **Isodiametric equality case for bodies of constant width `2`** (`main.tex:153`): `K` has the
volume of the unit ball if and only if `(K : Set E)` is a closed ball of radius `1`. -/
theorem volume_real_eq_closedBall_iff_exists_eq_of_hasConstantWidth_two {K : ConvexBody E}
    (hK : K.HasConstantWidth 2) :
    volume.real (K : Set E) = volume.real (Metric.closedBall (0 : E) 1) ↔
      ∃ c : E, (K : Set E) = Metric.closedBall c 1 := by
  have hdiam : Metric.diam (K : Set E) = 2 := diam_eq_of_hasConstantWidth hK
  have hhalf : Metric.diam (K : Set E) / 2 = 1 := by rw [hdiam]; norm_num
  have hfin_K : volume (K : Set E) ≠ ⊤ := K.isBounded.measure_lt_top.ne
  have hfin_B : volume (Metric.closedBall (0 : E) 1) ≠ ⊤ :=
    Metric.isBounded_closedBall.measure_lt_top.ne
  rw [measureReal_def, measureReal_def, ENNReal.toReal_eq_toReal_iff' hfin_K hfin_B]
  simpa [hhalf] using
    Measure.addHaar_eq_addHaar_closedBall_diam_div_two_iff_exists_eq volume K.isClosed K.isBounded
      K.nonempty (0 : E)

/-- A convex body `K` of constant width `2` satisfies `K.volumeRadius = 1` if and only if
`(K : Set E)` is a closed ball of radius `1` (`main.tex:153`). -/
theorem volumeRadius_eq_one_iff_exists_eq_closedBall_of_hasConstantWidth_two {K : ConvexBody E}
    (hK : K.HasConstantWidth 2) :
    K.volumeRadius = 1 ↔ ∃ c : E, (K : Set E) = Metric.closedBall c 1 := by
  rw [volumeRadius_eq_iff_volume_real_eq_closedBall,
    volume_real_eq_closedBall_iff_exists_eq_of_hasConstantWidth_two hK]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨zero_le_one, h⟩⟩

/-- Any convex body `K` of constant width `2` that is not a closed ball of radius `1` has strictly
sub-ball volume radius `K.volumeRadius < 1` (`main.tex:153, 339`). -/
theorem volumeRadius_lt_one_of_hasConstantWidth_two_of_ne_closedBall {K : ConvexBody E}
    (hK : K.HasConstantWidth 2) (hne : ∀ c : E, (K : Set E) ≠ Metric.closedBall c 1) :
    K.volumeRadius < 1 :=
  lt_of_le_of_ne (volumeRadius_le_one_of_hasConstantWidth_two hK)
    (mt (volumeRadius_eq_one_iff_exists_eq_closedBall_of_hasConstantWidth_two hK).mp
      (not_exists.mpr hne))

end IsodiametricConstantWidth

/-! ### Full-Dimensionality and Strict Sub-Ball Volume of `constWidthBody n` -/

section ConstWidthBodyVolume

/-- Inner ball containment: for every `n : ℕ`, the closed ball of radius `2 - √2` around the origin
is contained in `constWidthBody n`. -/
theorem closedBall_two_sub_sqrt_two_subset_constWidthBody (n : ℕ) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 - √2) ⊆
      (constWidthBody n : Set (EuclideanSpace ℝ (Fin n))) := by
  intro v hv
  rw [SetLike.mem_coe, mem_constWidthBody, EuclideanSpace.mem_constWidthSet]
  intro x hx
  have hv_norm : ‖v‖ ≤ 2 - √2 := mem_closedBall_zero_iff.mp hv
  have hle_sqrt : 2 - √2 ≤ √2 := by
    have hsq : (2 : ℝ) ^ 2 ≤ (2 * √2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have h2le : (2 : ℝ) ≤ 2 * √2 := by nlinarith [Real.sqrt_nonneg 2]
    linarith
  have hsqrt_le_two : √2 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hx_norm : ‖x‖ ≤ √2 := by
    rcases EuclideanSpace.mem_constWidthGen.mp hx with hx1 | hx2
    · obtain ⟨u, hu, rfl⟩ := Set.mem_smul_set.mp hx1
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
        (EuclideanSpace.mem_posUnitSphere.mp hu).1, mul_one]
    · obtain ⟨u, hu, rfl⟩ := Set.mem_smul_set.mp hx2
      rw [norm_smul, Real.norm_of_nonpos (sub_nonpos.mpr hsqrt_le_two), neg_sub,
        (EuclideanSpace.mem_posUnitSphere.mp hu).1, mul_one]
      exact hle_sqrt
  calc dist v x ≤ dist v 0 + dist 0 x := dist_triangle v 0 x
    _ = ‖v‖ + ‖x‖ := by rw [dist_zero_right, dist_zero_left]
    _ ≤ (2 - √2) + √2 := add_le_add hv_norm hx_norm
    _ = 2 := by ring

/-- For every `n : ℕ` (including `n = 0`), `EuclideanSpace.constWidthSet n` is a full-dimensional
convex body (`Convex.IsConvexBody`). -/
theorem isConvexBody_constWidthSet (n : ℕ) :
    Convex.IsConvexBody (EuclideanSpace.constWidthSet n) := by
  refine ⟨EuclideanSpace.convex_constWidthSet n, EuclideanSpace.isCompact_constWidthSet n, ?_⟩
  have hsqrt_lt_two : √2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos : 0 < 2 - √2 := sub_pos.mpr hsqrt_lt_two
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 - √2) ⊆
      EuclideanSpace.constWidthSet n :=
    Metric.ball_subset_closedBall.trans
      (by simpa [coe_constWidthBody] using closedBall_two_sub_sqrt_two_subset_constWidthBody n)
  exact ⟨0, mem_interior.mpr ⟨Metric.ball 0 (2 - √2), hsub, Metric.isOpen_ball,
    Metric.mem_ball_self hpos⟩⟩

/-- Strict sub-ball volume of `constWidthBody n` for `n ≥ 2` (`main.tex:339`):
`(constWidthBody n).volumeRadius < 1`. -/
theorem volumeRadius_constWidthBody_lt_one {n : ℕ} (hn : 2 ≤ n) :
    (constWidthBody n).volumeRadius < 1 := by
  have : NeZero n := ⟨by omega⟩
  exact volumeRadius_lt_one_of_hasConstantWidth_two_of_ne_closedBall
    (hasConstantWidth_constWidthBody n)
    (fun c ↦ constWidthBody_coe_ne_closedBall hn c 1)

end ConstWidthBodyVolume

/-! ### Smallest Effective Radius `minConstantWidthVolumeRadius` (`r_n`) and Blaschke Attainment -/

section MinVolumeRadius

/-- The smallest effective radius `r_n` of a convex body of constant width `2` in `ℝⁿ`
(`main.tex:155`). -/
noncomputable def minConstantWidthVolumeRadius (n : ℕ) : ℝ :=
  sInf (ConvexBody.volumeRadius ''
    {K : ConvexBody (EuclideanSpace ℝ (Fin n)) | K.HasConstantWidth 2})

/-- Definitional unfolding of `ConvexBody.minConstantWidthVolumeRadius`. -/
theorem minConstantWidthVolumeRadius_def (n : ℕ) :
    minConstantWidthVolumeRadius n =
      sInf (ConvexBody.volumeRadius ''
        {K : ConvexBody (EuclideanSpace ℝ (Fin n)) | K.HasConstantWidth 2}) :=
  rfl

/-- The set of volume radii of constant-width-`2` bodies in `ℝⁿ` is bounded below by `0`. -/
theorem bddBelow_image_volumeRadius_hasConstantWidth_two (n : ℕ) :
    BddBelow (ConvexBody.volumeRadius ''
      {K : ConvexBody (EuclideanSpace ℝ (Fin n)) | K.HasConstantWidth 2}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨K, _, rfl⟩
  exact K.volumeRadius_nonneg

/-- The set of convex bodies of constant width `2` in `ℝⁿ` is nonempty (witnessed by
`constWidthBody n`). -/
theorem nonempty_setOf_hasConstantWidth_two (n : ℕ) :
    {K : ConvexBody (EuclideanSpace ℝ (Fin n)) | K.HasConstantWidth 2}.Nonempty :=
  ⟨constWidthBody n, hasConstantWidth_constWidthBody n⟩

/-- Any convex body `K` of constant width `2` in `ℝⁿ` satisfies
`minConstantWidthVolumeRadius n ≤ K.volumeRadius`. -/
theorem minConstantWidthVolumeRadius_le_of_hasConstantWidth {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K.HasConstantWidth 2) :
    minConstantWidthVolumeRadius n ≤ K.volumeRadius :=
  csInf_le (bddBelow_image_volumeRadius_hasConstantWidth_two n) ⟨K, hK, rfl⟩

/-- `minConstantWidthVolumeRadius n ≤ (constWidthBody n).volumeRadius` for every `n : ℕ`. -/
theorem minConstantWidthVolumeRadius_le_constWidthBody (n : ℕ) :
    minConstantWidthVolumeRadius n ≤ (constWidthBody n).volumeRadius :=
  minConstantWidthVolumeRadius_le_of_hasConstantWidth (hasConstantWidth_constWidthBody n)

/-- **Blaschke attainment (`main.tex:155`)**: for every `n ≥ 1`, the infimum
`minConstantWidthVolumeRadius n` is attained by a convex body of constant width `2` in
`EuclideanSpace ℝ (Fin n)`. -/
theorem isLeast_minConstantWidthVolumeRadius (n : ℕ) [NeZero n] :
    IsLeast
      (ConvexBody.volumeRadius ''
        {K : ConvexBody (EuclideanSpace ℝ (Fin n)) | K.HasConstantWidth 2})
      (minConstantWidthVolumeRadius n) := by
  let E := EuclideanSpace ℝ (Fin n)
  let S : Set (ConvexBody E) := {K : ConvexBody E | K.HasConstantWidth 2}
  let S₀ : Set (ConvexBody E) := {K : ConvexBody E | (0 : E) ∈ K ∧ K.HasConstantWidth 2}
  have himg_eq : ConvexBody.volumeRadius '' S = ConvexBody.volumeRadius '' S₀ := by
    refine Subset.antisymm ?_ (Set.image_mono fun _ h ↦ h.2)
    rintro _ ⟨K, hK, rfl⟩
    obtain ⟨x₀, hx₀⟩ := K.nonempty
    let K' : ConvexBody E := ConvexBody.singleton (-x₀) + K
    have hK'0 : (0 : E) ∈ K' := by
      change (0 : E) ∈ (ConvexBody.singleton (-x₀) : Set E) + (K : Set E)
      exact ⟨-x₀, rfl, x₀, hx₀, neg_add_cancel x₀⟩
    have hK'cw : K'.HasConstantWidth 2 := by
      rw [ConvexBody.hasConstantWidth_iff]
      intro f hf
      have hsing_w : (ConvexBody.singleton (-x₀)).width f = 0 := by
        have hsup1 : (ConvexBody.singleton (-x₀)).supportFun f = f (-x₀) := by
          rw [ConvexBody.supportFun_def, ConvexBody.coe_singleton, Set.image_singleton,
            csSup_singleton]
        have hsup2 : (ConvexBody.singleton (-x₀)).supportFun (-f) = -f (-x₀) := by
          rw [ConvexBody.supportFun_def, ConvexBody.coe_singleton, Set.image_singleton,
            csSup_singleton, neg_apply]
        rw [ConvexBody.width_def, hsup1, hsup2, add_neg_cancel]
      rw [show K' = ConvexBody.singleton (-x₀) + K from rfl, ConvexBody.width_add, hsing_w,
        zero_add]
      exact (ConvexBody.hasConstantWidth_iff.mp hK) f hf
    have hK'vol : K'.volumeRadius = K.volumeRadius := by
      have hcoe : (K' : Set E) = (-x₀) +ᵥ (K : Set E) := by
        ext z
        simp only [K', ConvexBody.coe_add, ConvexBody.coe_singleton, Set.singleton_add,
          Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
      rw [_root_.ConvexBody.volumeRadius_def, _root_.ConvexBody.volumeRadius_def, hcoe,
        measureReal_def, measure_vadd, ← measureReal_def]
    exact ⟨K', ⟨hK'0, hK'cw⟩, hK'vol⟩
  have hS₀_sub : S₀ ⊆ {K : ConvexBody E | (K : Set E) ⊆ Metric.closedBall (0 : E) 2} := by
    rintro K ⟨h0, hK⟩ x hx
    have hdiam : Metric.diam (K : Set E) = 2 := diam_eq_of_hasConstantWidth hK
    rw [Metric.mem_closedBall, ← hdiam]
    exact Metric.dist_le_diam_of_mem K.isBounded hx h0
  have hclosed_zero : IsClosed {K : ConvexBody E | (0 : E) ∈ K} := by
    rw [← isSeqClosed_iff_isClosed]
    intro Kseq K hKseq hlim
    rw [Metric.tendsto_nhds] at hlim
    change (0 : E) ∈ (K : Set E)
    rw [K.isClosed.mem_iff_infDist_zero K.nonempty]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) Metric.infDist_nonneg
    rw [zero_add]
    obtain ⟨m, hm⟩ := (hlim ε hε).exists
    have h0m : (0 : E) ∈ (Kseq m : Set E) := hKseq m
    obtain ⟨y, hy, hdist⟩ :=
      exists_dist_lt_of_hausdorffDist_lt h0m hm _root_.ConvexBody.hausdorffEDist_ne_top
    exact (Metric.infDist_le_dist_of_mem hy).trans hdist.le
  have hclosed_cw : IsClosed S := by
    have heq : S = ⋂ (f : StrongDual ℝ E) (_ : ‖f‖ = 1), {K : ConvexBody E | K.width f = 2} := by
      ext K
      simp [S, _root_.ConvexBody.hasConstantWidth_iff]
    rw [heq]
    refine isClosed_iInter fun f ↦ isClosed_iInter fun hf ↦ ?_
    have hcont_sup : ∀ g : StrongDual ℝ E, ‖g‖ = 1 →
        Continuous (fun K : ConvexBody E ↦ K.supportFun g) := by
      intro g hg
      refine (LipschitzWith.of_dist_le_mul (K := 1) fun K L ↦ ?_).continuous
      have hg_mem : g ∈ Metric.closedBall (0 : StrongDual ℝ E) 1 :=
        mem_closedBall_zero_iff.mpr hg.le
      have hcoe := BoundedContinuousFunction.dist_coe_le_dist
        (f := K.radstromEmbedding) (g := L.radstromEmbedding) ⟨g, hg_mem⟩
      rw [ConvexBody.radstromEmbedding_apply, ConvexBody.radstromEmbedding_apply,
        (ConvexBody.isometry_radstromEmbedding (V := E)).dist_eq] at hcoe
      simpa using hcoe
    have hcont_w : Continuous (fun K : ConvexBody E ↦ K.width f) := by
      simp_rw [ConvexBody.width_def]
      exact (hcont_sup f hf).add (hcont_sup (-f) (by simpa using hf))
    exact isClosed_eq hcont_w continuous_const
  have hS₀_closed : IsClosed S₀ := hclosed_zero.inter hclosed_cw
  have hS₀_compact : IsCompact S₀ :=
    (ConvexBody.isCompact_setOf_subset (isCompact_closedBall (0 : E) 2)).of_isClosed_subset
      hS₀_closed hS₀_sub
  have hS₀_ne : S₀.Nonempty :=
    ⟨constWidthBody n, EuclideanSpace.zero_mem_constWidthSet n, hasConstantWidth_constWidthBody n⟩
  obtain ⟨K₀, hK₀_mem, hK₀_min⟩ :=
    hS₀_compact.exists_isMinOn hS₀_ne ConvexBody.continuous_volumeRadius.continuousOn
  have hleast_val : IsLeast (ConvexBody.volumeRadius '' S) K₀.volumeRadius := by
    rw [himg_eq]
    refine ⟨⟨K₀, hK₀_mem, rfl⟩, ?_⟩
    rintro _ ⟨K, hK, rfl⟩
    exact hK₀_min hK
  have hinf_eq : minConstantWidthVolumeRadius n = K₀.volumeRadius := by
    rw [minConstantWidthVolumeRadius_def]
    exact hleast_val.csInf_eq
  rwa [hinf_eq]

/-- For every `n ≥ 1`, `0 < minConstantWidthVolumeRadius n` (`main.tex:155`). -/
theorem minConstantWidthVolumeRadius_pos (n : ℕ) [NeZero n] :
    0 < minConstantWidthVolumeRadius n := by
  obtain ⟨K, hK, hK_eq⟩ := (isLeast_minConstantWidthVolumeRadius n).1
  rw [← hK_eq]
  exact volumeRadius_pos_of_hasConstantWidth_pos hK zero_lt_two

/-- For every `n ≥ 1`, `minConstantWidthVolumeRadius n ≤ 1` (`main.tex:155`). -/
theorem minConstantWidthVolumeRadius_le_one (n : ℕ) [NeZero n] :
    minConstantWidthVolumeRadius n ≤ 1 :=
  (minConstantWidthVolumeRadius_le_constWidthBody n).trans
    (volumeRadius_le_one_of_hasConstantWidth_two (hasConstantWidth_constWidthBody n))

/-- For every `n ≥ 2`, `minConstantWidthVolumeRadius n < 1` (`main.tex:339`). -/
theorem minConstantWidthVolumeRadius_lt_one {n : ℕ} (hn : 2 ≤ n) :
    minConstantWidthVolumeRadius n < 1 :=
  (minConstantWidthVolumeRadius_le_constWidthBody n).trans_lt
    (volumeRadius_constWidthBody_lt_one hn)

/-- In dimension `n = 1`, every convex body of constant width `2` is a closed ball of radius `1`,
and `minConstantWidthVolumeRadius 1 = 1`. -/
theorem minConstantWidthVolumeRadius_one : minConstantWidthVolumeRadius 1 = 1 := by
  refine le_antisymm (minConstantWidthVolumeRadius_le_one 1) ?_
  refine le_csInf ((nonempty_setOf_hasConstantWidth_two 1).image _) ?_
  rintro _ ⟨K, hK, rfl⟩
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  let f₀ : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) e₀
  have hf₀ : ‖f₀‖ = 1 := by rw [LinearIsometryEquiv.norm_map, he₀]
  have hw : K.width f₀ = 2 := (ConvexBody.hasConstantWidth_iff.mp hK) f₀ hf₀
  obtain ⟨x, hx⟩ := K.exists_mem_supportFace f₀
  obtain ⟨y, hy⟩ := K.exists_mem_supportFace (-f₀)
  obtain ⟨hx_mem, hx_eq⟩ := ConvexBody.mem_supportFace.mp hx
  obtain ⟨hy_mem, hy_eq⟩ := ConvexBody.mem_supportFace.mp hy
  have hf₀_apply : ∀ z : EuclideanSpace ℝ (Fin 1), f₀ z = z.ofLp 0 := fun z ↦ by
    simp [f₀, e₀, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
  have hxy_diff : x.ofLp 0 - y.ofLp 0 = 2 := by
    have h1 : f₀ x = x.ofLp 0 := hf₀_apply x
    have h2 : (-f₀) y = -y.ofLp 0 := by
      rw [neg_apply, hf₀_apply]
    rw [ConvexBody.width_def, ← hx_eq, ← hy_eq, h1, h2] at hw
    linarith
  let c : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • (x + y)
  have hc0 : c.ofLp 0 = (x.ofLp 0 + y.ofLp 0) / 2 := by
    simp only [c, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  have hnorm_finOne : ∀ z : EuclideanSpace ℝ (Fin 1), ‖z‖ = |z.ofLp 0| := fun z ↦ by
    have hsq : ‖z‖ ^ 2 = (z.ofLp 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    rw [← Real.sqrt_sq (norm_nonneg z), hsq, Real.sqrt_sq_eq_abs]
  have hK_eq : (K : Set (EuclideanSpace ℝ (Fin 1))) = Metric.closedBall c 1 := by
    ext z
    rw [SetLike.mem_coe, Metric.mem_closedBall, dist_eq_norm, hnorm_finOne, PiLp.sub_apply]
    constructor
    · intro hz
      have hzx : z.ofLp 0 ≤ x.ofLp 0 := by
        have h := K.apply_le_supportFun f₀ hz
        rwa [← hx_eq, hf₀_apply, hf₀_apply] at h
      have hyz : y.ofLp 0 ≤ z.ofLp 0 := by
        have h := K.apply_le_supportFun (-f₀) hz
        rw [← hy_eq, neg_apply, neg_apply, hf₀_apply, hf₀_apply] at h
        linarith
      rw [abs_le]
      constructor <;> linarith
    · intro hz
      rw [abs_le] at hz
      have hyz : y.ofLp 0 ≤ z.ofLp 0 := by linarith
      have hzx : z.ofLp 0 ≤ x.ofLp 0 := by linarith
      let a : ℝ := (z.ofLp 0 - y.ofLp 0) / 2
      let b : ℝ := (x.ofLp 0 - z.ofLp 0) / 2
      have ha : 0 ≤ a := by dsimp [a]; linarith
      have hb : 0 ≤ b := by dsimp [b]; linarith
      have hab : a + b = 1 := by dsimp [a, b]; linarith
      have hz_eq : z = a • x + b • y := by
        ext i
        obtain rfl : i = 0 := Fin.eq_zero i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, a, b]
        have hlin : (z.ofLp 0 - y.ofLp 0) / 2 * x.ofLp 0 +
            (x.ofLp 0 - z.ofLp 0) / 2 * y.ofLp 0 =
            z.ofLp 0 * ((x.ofLp 0 - y.ofLp 0) / 2) := by ring
        rw [hlin, hxy_diff]
        ring
      rw [hz_eq]
      exact K.convex hx_mem hy_mem ha hb hab
  exact ((volumeRadius_eq_one_iff_exists_eq_closedBall_of_hasConstantWidth_two hK).mpr
    ⟨c, hK_eq⟩).ge

end MinVolumeRadius

end ConvexBody

end Papers.arxiv_2405_18501
