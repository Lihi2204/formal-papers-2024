module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Włodzimierz Zwonek, "Burns-Krantz rigidity
   in non-smooth domains", arXiv:2409.10700, https://arxiv.org/abs/2409.10700, DOI:
   https://doi.org/10.4153/S0008439525000311. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.SymmetrizedBidisc
public import PaperLib.Analysis.SeveralComplexVariables.Biholomorphism
public import Papers.arxiv_2409_10700.DiscRigidity

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Symmetrized Bidisc Topology, Universal Carathéodory Functions, and Complex Geodesics

This module formalizes the geometric setup and geodesic descriptions for the symmetrized bidisc
`Complex.symmetrizedBidisc` from Section 3 of Włodzimierz Zwonek's *Burns-Krantz rigidity in
non-smooth domains* (`arXiv:2409.10700`).

## Main declarations

- `symmetrizedBidiscShilovBoundary`, `symmetrizedBidiscShilovBoundary_subset_frontier`,
  `isConnected_symmetrizedBidisc`, `symmetrizedBidiscRot`, `exists_rot_eq_one_add_of_mem_shilov`:
  Shilov boundary, topological connectedness, and rotational symmetries.
- `psi`, `psi_mem_ball_of_mem_symmetrizedBidisc`, `mem_symmetrizedBidisc_iff_psi`,
  `differentiableOn_psi`, `psi_lipschitzAtBoundary_of_ne`, `not_continuousAt_psi_two_mul_sq`,
  `not_isLipschitzAtBoundaryPt_psi_two_mul_sq`: universal Carathéodory functions ($\Psi_\omega$),
  Agler–Young membership characterization, boundary Lipschitz regularity away from
  `(2 * ω, ω ^ 2)`, and discontinuity / non-Lipschitzness at `(2 * ω, ω ^ 2)` for `‖ω‖ = 1`.
- `royalGeodesic`, `royalGeodesic_isComplexGeodesic`, `royalGeodesic_isLeftInverse_of_norm_eq_one`,
  `psi_royalGeodesic_isLeftInverseUpToAut_iff`, `royalGeodesic_mem_shilov`: royal geodesic, its
  left inverses, and Shilov boundary trace.
- `flatGeodesic`, `flatGeodesic_isComplexGeodesic`, `psi_flatGeodesic_eq_moebius`,
  `psi_flatGeodesic_isLeftInverseUpToAut`, `exists_flatGeodesic_inv_psi_one`,
  `flatGeodesic_ne_two_one`: flat geodesics, boundary-Lipschitz inverses, and avoidance of
  `(2, 1)`.
- `geodesicFt`, `geodesicFt_mapsTo`, `neg_psi_one_geodesicFt`, `geodesicFt_deriv_one`,
  `psi_geodesicFt_deriv_zero_iff`: family $f_t$ joining `(0, 0)` to `(2, 1)` and derivative
  characterization among $\{\Psi_\omega\}$.

## Source correspondence

- `main.tex` (`arXiv:2409.10700`): Section 3 setup (lines 385–415)
  and Remark 3.2 (`\label{remark:description-left-inverses}`, lines 416–439).
-/

namespace Papers.arxiv_2409_10700

@[expose] public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

/-! ### Section 1: Shilov boundary, topology, and rotations of `Complex.symmetrizedBidisc` -/

section ShilovAndRotations

/-- The Shilov boundary of `Complex.symmetrizedBidisc`, defined as the image of the torus
`Metric.sphere (0 : ℂ) 1 ×ˢ Metric.sphere (0 : ℂ) 1` under `Complex.symmetrizationMap`. -/
noncomputable def symmetrizedBidiscShilovBoundary : Set (ℂ × ℂ) :=
  Complex.symmetrizationMap '' (Metric.sphere (0 : ℂ) 1 ×ˢ Metric.sphere (0 : ℂ) 1)

/-- Defining formula for `symmetrizedBidiscShilovBoundary`. -/
theorem symmetrizedBidiscShilovBoundary_def :
    symmetrizedBidiscShilovBoundary =
      Complex.symmetrizationMap '' (Metric.sphere (0 : ℂ) 1 ×ˢ Metric.sphere (0 : ℂ) 1) := rfl

/-- Membership characterization for `symmetrizedBidiscShilovBoundary`. -/
@[simp]
theorem mem_symmetrizedBidiscShilovBoundary_iff {w : ℂ × ℂ} :
    w ∈ symmetrizedBidiscShilovBoundary ↔
      ∃ z₁ z₂ : ℂ, ‖z₁‖ = 1 ∧ ‖z₂‖ = 1 ∧ (z₁ + z₂, z₁ * z₂) = w := by
  simp only [symmetrizedBidiscShilovBoundary_def, Set.mem_image, Set.mem_prod,
    Metric.mem_sphere, dist_zero_right, Prod.exists, Complex.symmetrizationMap_apply, and_assoc]

private lemma continuous_symmetrizationMap : Continuous Complex.symmetrizationMap := by
  have heq : Complex.symmetrizationMap = fun z : ℂ × ℂ ↦ (z.1 + z.2, z.1 * z.2) :=
    funext fun z ↦ Complex.symmetrizationMap_def z
  rw [heq]
  fun_prop

/-- Closure of `Complex.symmetrizedBidisc` equals the image of `closedBall 0 1 ×ˢ closedBall 0 1`
under `Complex.symmetrizationMap`. -/
theorem closure_symmetrizedBidisc_eq :
    closure Complex.symmetrizedBidisc =
      Complex.symmetrizationMap ''
        (Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1) := by
  refine Subset.antisymm ?_ ?_
  · have hcompact : IsCompact
        (Complex.symmetrizationMap ''
          (Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1)) :=
      ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)).image
        continuous_symmetrizationMap
    exact closure_minimal
      (Set.image_mono (Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall))
      hcompact.isClosed
  · rintro _ ⟨⟨z₁, z₂⟩, ⟨hz₁, hz₂⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hz₁ hz₂
    have htend : Tendsto (fun r : ℝ ↦ Complex.symmetrizationMap ((r : ℂ) * z₁, (r : ℂ) * z₂))
        (𝓝[<] 1) (𝓝 (Complex.symmetrizationMap (z₁, z₂))) := by
      have hcont :
          Continuous fun r : ℝ ↦ Complex.symmetrizationMap ((r : ℂ) * z₁, (r : ℂ) * z₂) :=
        continuous_symmetrizationMap.comp
          ((Complex.continuous_ofReal.mul continuous_const).prodMk
            (Complex.continuous_ofReal.mul continuous_const))
      simpa using (hcont.continuousAt.tendsto (x := (1 : ℝ))).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    refine ⟨((r : ℂ) * z₁, (r : ℂ) * z₂), ⟨?_, ?_⟩, rfl⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr0.le]
      exact (mul_le_of_le_one_right hr0.le hz₁).trans_lt hr1
    · rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr0.le]
      exact (mul_le_of_le_one_right hr0.le hz₂).trans_lt hr1

/-- Every point of `symmetrizedBidiscShilovBoundary` lies in
`frontier Complex.symmetrizedBidisc`. -/
theorem symmetrizedBidiscShilovBoundary_subset_frontier :
    symmetrizedBidiscShilovBoundary ⊆ frontier Complex.symmetrizedBidisc := by
  intro w hw
  rw [Complex.isOpen_symmetrizedBidisc.frontier_eq]
  refine ⟨?_, fun hmem ↦ ?_⟩
  · rw [closure_symmetrizedBidisc_eq]
    exact Set.image_mono (Set.prod_mono Metric.sphere_subset_closedBall
      Metric.sphere_subset_closedBall) hw
  · rw [mem_symmetrizedBidiscShilovBoundary_iff] at hw
    rcases hw with ⟨z₁, z₂, h₁, h₂, rfl⟩
    rw [Complex.mem_symmetrizedBidisc_iff, norm_mul, h₁, h₂, mul_one, one_pow, sub_self] at hmem
    exact (norm_nonneg _).not_gt hmem

/-- The symmetrized bidisc is connected. -/
theorem isConnected_symmetrizedBidisc : IsConnected Complex.symmetrizedBidisc := by
  have hball : IsConnected (Metric.ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).isConnected (Metric.nonempty_ball.mpr one_pos)
  exact (hball.prod hball).image Complex.symmetrizationMap continuous_symmetrizationMap.continuousOn

/-- Rotational symmetry `(s, p) ↦ (u * s, u ^ 2 * p)` of the symmetrized bidisc. -/
def symmetrizedBidiscRot (u : ℂ) (q : ℂ × ℂ) : ℂ × ℂ := (u * q.1, u ^ 2 * q.2)

/-- Defining formula for `symmetrizedBidiscRot`. -/
theorem symmetrizedBidiscRot_def (u : ℂ) (q : ℂ × ℂ) :
    symmetrizedBidiscRot u q = (u * q.1, u ^ 2 * q.2) := rfl

/-- Evaluation of `symmetrizedBidiscRot`. -/
@[simp]
theorem symmetrizedBidiscRot_apply (u : ℂ) (q : ℂ × ℂ) :
    symmetrizedBidiscRot u q = (u * q.1, u ^ 2 * q.2) := rfl

/-- Action of `symmetrizedBidiscRot u` on `Complex.symmetrizationMap`. -/
theorem symmetrizedBidiscRot_symmetrizationMap (u z₁ z₂ : ℂ) :
    symmetrizedBidiscRot u (Complex.symmetrizationMap (z₁, z₂)) =
      Complex.symmetrizationMap (u * z₁, u * z₂) := by
  simp only [symmetrizedBidiscRot_apply, Complex.symmetrizationMap_apply]
  ext <;> ring

/-- Continuous `ℂ`-linear equivalence induced by `symmetrizedBidiscRot u` for `u ≠ 0`. -/
noncomputable def symmetrizedBidiscRotCLE (u : ℂ) (hu : u ≠ 0) : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) where
  toFun := symmetrizedBidiscRot u
  invFun := symmetrizedBidiscRot u⁻¹
  left_inv q := by
    ext <;> simp [symmetrizedBidiscRot_apply, inv_mul_cancel_left₀ hu,
      inv_mul_cancel_left₀ (pow_ne_zero 2 hu)]
  right_inv q := by
    ext <;> simp [symmetrizedBidiscRot_apply, mul_inv_cancel_left₀ hu,
      mul_inv_cancel_left₀ (pow_ne_zero 2 hu)]
  map_add' _ _ := by ext <;> simp [symmetrizedBidiscRot_apply] <;> ring
  map_smul' _ _ := by ext <;> simp [symmetrizedBidiscRot_apply] <;> ring
  continuous_toFun := by unfold symmetrizedBidiscRot; fun_prop
  continuous_invFun := by unfold symmetrizedBidiscRot; fun_prop

@[simp]
theorem symmetrizedBidiscRotCLE_apply (u : ℂ) (hu : u ≠ 0) (q : ℂ × ℂ) :
    symmetrizedBidiscRotCLE u hu q = symmetrizedBidiscRot u q := rfl

/-- For `‖u‖ = 1`, `symmetrizedBidiscRot u` maps `Complex.symmetrizedBidisc` onto itself. -/
theorem image_symmetrizedBidiscRot {u : ℂ} (hu : ‖u‖ = 1) :
    symmetrizedBidiscRot u '' Complex.symmetrizedBidisc = Complex.symmetrizedBidisc := by
  have hne : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; exact one_pos)
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨q, ⟨⟨z₁, z₂⟩, ⟨hz₁, hz₂⟩, rfl⟩, rfl⟩
    rw [symmetrizedBidiscRot_symmetrizationMap]
    refine ⟨(u * z₁, u * z₂), ⟨?_, ?_⟩, rfl⟩
    · simpa [Metric.mem_ball, dist_zero_right, hu] using hz₁
    · simpa [Metric.mem_ball, dist_zero_right, hu] using hz₂
  · rintro q ⟨⟨z₁, z₂⟩, ⟨hz₁, hz₂⟩, rfl⟩
    refine ⟨Complex.symmetrizationMap (u⁻¹ * z₁, u⁻¹ * z₂),
      ⟨(u⁻¹ * z₁, u⁻¹ * z₂), ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · simpa [Metric.mem_ball, dist_zero_right, hu] using hz₁
    · simpa [Metric.mem_ball, dist_zero_right, hu] using hz₂
    · rw [symmetrizedBidiscRot_symmetrizationMap, mul_inv_cancel_left₀ hne,
        mul_inv_cancel_left₀ hne]

/-- For `‖u‖ = 1`, `symmetrizedBidiscRot u` maps `Complex.symmetrizedBidisc` into itself. -/
theorem mapsTo_symmetrizedBidiscRot {u : ℂ} (hu : ‖u‖ = 1) :
    Set.MapsTo (symmetrizedBidiscRot u) Complex.symmetrizedBidisc Complex.symmetrizedBidisc := by
  intro q hq
  rw [← image_symmetrizedBidiscRot hu]
  exact Set.mem_image_of_mem _ hq

/-- For `‖u‖ = 1`, `symmetrizedBidiscRot u` maps `symmetrizedBidiscShilovBoundary` onto itself. -/
theorem image_symmetrizedBidiscRot_shilov {u : ℂ} (hu : ‖u‖ = 1) :
    symmetrizedBidiscRot u '' symmetrizedBidiscShilovBoundary =
      symmetrizedBidiscShilovBoundary := by
  have hne : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; exact one_pos)
  ext w
  simp only [Set.mem_image, mem_symmetrizedBidiscShilovBoundary_iff]
  constructor
  · rintro ⟨q, ⟨z₁, z₂, h₁, h₂, rfl⟩, rfl⟩
    refine ⟨u * z₁, u * z₂, by simp [hu, h₁], by simp [hu, h₂], ?_⟩
    ext <;> simp <;> ring
  · rintro ⟨z₁, z₂, h₁, h₂, rfl⟩
    refine ⟨(u⁻¹ * z₁ + u⁻¹ * z₂, (u⁻¹ * z₁) * (u⁻¹ * z₂)),
      ⟨u⁻¹ * z₁, u⁻¹ * z₂, by simp [norm_inv, hu, h₁],
        by simp [norm_inv, hu, h₂], rfl⟩, ?_⟩
    ext <;> simp [symmetrizedBidiscRot_apply] <;> field_simp [hne]

/-- For `‖u‖ = 1`, `symmetrizedBidiscRot u` is a biholomorphism of `Complex.symmetrizedBidisc`. -/
theorem symmetrizedBidiscRot_isBiholomorphicOn {u : ℂ} (hu : ‖u‖ = 1) :
    Complex.IsBiholomorphicOn (symmetrizedBidiscRot u)
      Complex.symmetrizedBidisc Complex.symmetrizedBidisc := by
  have hne : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; exact one_pos)
  have h := (symmetrizedBidiscRotCLE u hne).isBiholomorphicOn Complex.symmetrizedBidisc
  have hcoe : (symmetrizedBidiscRotCLE u hne : ℂ × ℂ → ℂ × ℂ) = symmetrizedBidiscRot u := rfl
  rwa [hcoe, image_symmetrizedBidiscRot hu] at h

/-- Burns–Krantz rigidity on `Complex.symmetrizedBidisc` is invariant under
`symmetrizedBidiscRot u` for `‖u‖ = 1`. -/
theorem hasBurnsKrantzRigidityAt_symmetrizedBidiscRot_iff {u : ℂ} (hu : ‖u‖ = 1) (w : ℂ × ℂ) :
    HasBurnsKrantzRigidityAt Complex.symmetrizedBidisc (symmetrizedBidiscRot u w) ↔
      HasBurnsKrantzRigidityAt Complex.symmetrizedBidisc w := by
  have hne : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; exact one_pos)
  have h := hasBurnsKrantzRigidityAt_continuousLinearEquiv_iff
    (symmetrizedBidiscRotCLE u hne) Complex.symmetrizedBidisc w
  have hcoe : (symmetrizedBidiscRotCLE u hne : ℂ × ℂ → ℂ × ℂ) = symmetrizedBidiscRot u := rfl
  rwa [hcoe, image_symmetrizedBidiscRot hu] at h

/-- Every point of `symmetrizedBidiscShilovBoundary` can be rotated to `(1 + ω, ω)` with
`‖ω‖ = 1`. -/
theorem exists_rot_eq_one_add_of_mem_shilov {w : ℂ × ℂ}
    (hw : w ∈ symmetrizedBidiscShilovBoundary) :
    ∃ u ω : ℂ, ‖u‖ = 1 ∧ ‖ω‖ = 1 ∧ symmetrizedBidiscRot u w = (1 + ω, ω) := by
  rw [mem_symmetrizedBidiscShilovBoundary_iff] at hw
  rcases hw with ⟨z₁, z₂, h₁, h₂, rfl⟩
  have hz₁ : z₁ ≠ 0 := norm_pos_iff.mp (by rw [h₁]; exact one_pos)
  refine ⟨z₁⁻¹, z₁⁻¹ * z₂, by simp [h₁], by simp [h₁, h₂], ?_⟩
  ext <;> simp [symmetrizedBidiscRot_apply] <;> field_simp [hz₁]

end ShilovAndRotations

/-! ### Section 2: Universal Carathéodory functions `psi` ($\Psi_\omega$) -/

section UniversalCaratheodory

/-- The universal Carathéodory function $\Psi_\omega(s, p) = (2p - \omega s)/(2 - \bar{\omega} s)$
on the symmetrized bidisc. -/
noncomputable def psi (ω : ℂ) (q : ℂ × ℂ) : ℂ :=
  (2 * q.2 - ω * q.1) / (2 - starRingEnd ℂ ω * q.1)

/-- Defining formula for `psi`. -/
theorem psi_def (ω : ℂ) (q : ℂ × ℂ) :
    psi ω q = (2 * q.2 - ω * q.1) / (2 - starRingEnd ℂ ω * q.1) := rfl

/-- Evaluation of `psi`. -/
@[simp]
theorem psi_apply (ω : ℂ) (q : ℂ × ℂ) :
    psi ω q = (2 * q.2 - ω * q.1) / (2 - starRingEnd ℂ ω * q.1) := rfl

private lemma norm_sq_two_sub_conj_sub (ω s p : ℂ) :
    ‖2 - starRingEnd ℂ ω * s‖ ^ 2 - ‖2 * p - ω * s‖ ^ 2 =
      4 * (1 - ‖p‖ ^ 2 - (starRingEnd ℂ ω * (s - starRingEnd ℂ s * p)).re) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat,
    Complex.im_ofNat]
  ring

private lemma norm_sq_two_sub_conj_sub_pos {ω s p : ℂ} (hω : ‖ω‖ ≤ 1)
    (hq : (s, p) ∈ Complex.symmetrizedBidisc) :
    0 < ‖2 - starRingEnd ℂ ω * s‖ ^ 2 - ‖2 * p - ω * s‖ ^ 2 := by
  rw [Complex.mem_symmetrizedBidisc_iff] at hq
  have hre : (starRingEnd ℂ ω * (s - starRingEnd ℂ s * p)).re < 1 - ‖p‖ ^ 2 := by
    calc
      (starRingEnd ℂ ω * (s - starRingEnd ℂ s * p)).re ≤
          ‖starRingEnd ℂ ω * (s - starRingEnd ℂ s * p)‖ := Complex.re_le_norm _
      _ = ‖ω‖ * ‖s - starRingEnd ℂ s * p‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ 1 * ‖s - starRingEnd ℂ s * p‖ := mul_le_mul_of_nonneg_right hω (norm_nonneg _)
      _ < 1 - ‖p‖ ^ 2 := by simpa using hq
  rw [norm_sq_two_sub_conj_sub]
  linarith

/-- For `‖ω‖ ≤ 1` and `q ∈ Complex.symmetrizedBidisc`, `2 - starRingEnd ℂ ω * q.1 ≠ 0`. -/
theorem two_sub_conj_mul_ne_zero_of_mem_symmetrizedBidisc {ω : ℂ} (hω : ‖ω‖ ≤ 1) {q : ℂ × ℂ}
    (hq : q ∈ Complex.symmetrizedBidisc) : 2 - starRingEnd ℂ ω * q.1 ≠ 0 := by
  have hdiff := norm_sq_two_sub_conj_sub_pos hω hq
  intro h0
  rw [h0, norm_zero, sq, zero_mul, zero_sub] at hdiff
  linarith [sq_nonneg ‖2 * q.2 - ω * q.1‖]

/-- The denominator `2 - conj ω * q.1` is nonzero on `closure Complex.symmetrizedBidisc` away
from `(2 * ω, ω ^ 2)`. -/
theorem two_sub_conj_mul_ne_zero_of_mem_closure {ω : ℂ} (hω : ‖ω‖ ≤ 1) {q : ℂ × ℂ}
    (hq : q ∈ closure Complex.symmetrizedBidisc) (hne : q ≠ (2 * ω, ω ^ 2)) :
    2 - starRingEnd ℂ ω * q.1 ≠ 0 := by
  rw [closure_symmetrizedBidisc_eq] at hq
  rcases hq with ⟨⟨z₁, z₂⟩, ⟨hz₁, hz₂⟩, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hz₁ hz₂
  intro h0
  have hsum : starRingEnd ℂ ω * (z₁ + z₂) = 2 := by
    simpa [Complex.symmetrizationMap_apply] using (sub_eq_zero.mp h0).symm
  have hnorm2 : 2 = ‖ω‖ * ‖z₁ + z₂‖ := by
    have := congrArg norm hsum
    simpa [norm_mul, Complex.norm_conj] using this.symm
  have hnorm_sum : ‖z₁ + z₂‖ ≤ 2 := (norm_add_le z₁ z₂).trans (by linarith)
  have hω_eq : ‖ω‖ = 1 := by nlinarith [norm_nonneg ω, norm_nonneg (z₁ + z₂)]
  have h1 : (starRingEnd ℂ ω * z₁).re ≤ 1 :=
    (Complex.re_le_norm _).trans (by simp [hω_eq, hz₁])
  have h2 : (starRingEnd ℂ ω * z₂).re ≤ 1 :=
    (Complex.re_le_norm _).trans (by simp [hω_eq, hz₂])
  have hre : (starRingEnd ℂ ω * z₁).re + (starRingEnd ℂ ω * z₂).re = 2 := by
    have hmul : starRingEnd ℂ ω * z₁ + starRingEnd ℂ ω * z₂ = 2 := by rw [← mul_add, hsum]
    simpa only [← Complex.add_re, Complex.re_ofNat] using congrArg Complex.re hmul
  have him (z : ℂ) (hz : ‖z‖ ≤ 1) (hre1 : (starRingEnd ℂ ω * z).re = 1) :
      starRingEnd ℂ ω * z = 1 := by
    have hns : (starRingEnd ℂ ω * z).re ^ 2 + (starRingEnd ℂ ω * z).im ^ 2 ≤ 1 := by
      simp only [sq]
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_conj, hω_eq,
        one_mul]
      exact pow_le_one₀ (norm_nonneg z) hz
    rw [hre1, one_pow] at hns
    have him0 : (starRingEnd ℂ ω * z).im = 0 := by nlinarith [sq_nonneg (starRingEnd ℂ ω * z).im]
    exact Complex.ext hre1 (by simpa using him0)
  have hωc : ω * starRingEnd ℂ ω = 1 := by simp [Complex.mul_conj', hω_eq]
  have hz₁_eq : z₁ = ω := by
    have hmul := congrArg (ω * ·) (him z₁ hz₁ (by linarith))
    simpa [← mul_assoc, hωc] using hmul
  have hz₂_eq : z₂ = ω := by
    have hmul := congrArg (ω * ·) (him z₂ hz₂ (by linarith))
    simpa [← mul_assoc, hωc] using hmul
  apply hne
  rw [Complex.symmetrizationMap_apply, hz₁_eq, hz₂_eq]
  ext <;> ring

/-- For `‖ω‖ < 1`, the denominator `2 - conj ω * q.1` never vanishes on
`closure Complex.symmetrizedBidisc`. -/
theorem two_sub_conj_mul_ne_zero_of_norm_lt_one {ω : ℂ} (hω : ‖ω‖ < 1) {q : ℂ × ℂ}
    (hq : q ∈ closure Complex.symmetrizedBidisc) : 2 - starRingEnd ℂ ω * q.1 ≠ 0 := by
  rw [closure_symmetrizedBidisc_eq] at hq
  rcases hq with ⟨⟨z₁, z₂⟩, ⟨hz₁, hz₂⟩, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hz₁ hz₂
  have hlt : ‖starRingEnd ℂ ω * (z₁ + z₂)‖ < 2 := by
    rw [norm_mul, Complex.norm_conj]
    have hsum : ‖z₁ + z₂‖ ≤ 2 := (norm_add_le z₁ z₂).trans (by linarith)
    nlinarith [norm_nonneg ω, norm_nonneg (z₁ + z₂)]
  intro h0
  have h2 : (2 : ℂ) = starRingEnd ℂ ω * (z₁ + z₂) := by
    simpa [Complex.symmetrizationMap_apply] using sub_eq_zero.mp h0
  have hnorm2 := congrArg norm h2
  simp only [Complex.norm_ofNat] at hnorm2
  linarith

/-- For `‖ω‖ ≤ 1` and `q ∈ Complex.symmetrizedBidisc`, `psi ω q ∈ Metric.ball (0 : ℂ) 1`. -/
theorem psi_mem_ball_of_mem_symmetrizedBidisc {ω : ℂ} (hω : ‖ω‖ ≤ 1) {q : ℂ × ℂ}
    (hq : q ∈ Complex.symmetrizedBidisc) :
    psi ω q ∈ Metric.ball (0 : ℂ) 1 := by
  have hdiff := norm_sq_two_sub_conj_sub_pos hω hq
  have hden_pos : 0 < ‖2 - starRingEnd ℂ ω * q.1‖ :=
    norm_pos_iff.mpr (two_sub_conj_mul_ne_zero_of_mem_symmetrizedBidisc hω hq)
  have hnum_lt : ‖2 * q.2 - ω * q.1‖ < ‖2 - starRingEnd ℂ ω * q.1‖ :=
    (abs_lt_of_sq_lt_sq' (by linarith) hden_pos.le).2
  rw [Metric.mem_ball, dist_zero_right, psi_apply, norm_div]
  exact (div_lt_one hden_pos).mpr hnum_lt

/-- `psi ω` maps `Complex.symmetrizedBidisc` into `Metric.ball (0 : ℂ) 1` when `‖ω‖ ≤ 1`. -/
theorem psi_mapsTo_ball {ω : ℂ} (hω : ‖ω‖ ≤ 1) :
    Set.MapsTo (psi ω) Complex.symmetrizedBidisc (Metric.ball (0 : ℂ) 1) :=
  fun _ hq ↦ psi_mem_ball_of_mem_symmetrizedBidisc hω hq

private lemma hasStrictFDerivAt_psi_of_ne (ω : ℂ) {q : ℂ × ℂ}
    (hq : 2 - starRingEnd ℂ ω * q.1 ≠ 0) :
    ∃ D : (ℂ × ℂ) →L[ℂ] ℂ, HasStrictFDerivAt (psi ω) D q := by
  let L₁ : (ℂ × ℂ) →L[ℂ] ℂ :=
    (2 : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ - ω • ContinuousLinearMap.fst ℂ ℂ ℂ
  let L₂ : (ℂ × ℂ) →L[ℂ] ℂ := starRingEnd ℂ ω • ContinuousLinearMap.fst ℂ ℂ ℂ
  have hnum : HasStrictFDerivAt (fun r : ℂ × ℂ ↦ 2 * r.2 - ω * r.1) L₁ q := by
    simpa [L₁, smul_eq_mul] using
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasStrictFDerivAt.const_smul (2 : ℂ)).fun_sub
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasStrictFDerivAt.const_smul ω)
  have hden : HasStrictFDerivAt (fun r : ℂ × ℂ ↦ 2 - starRingEnd ℂ ω * r.1) (-L₂) q := by
    simpa [L₂, smul_eq_mul] using (hasStrictFDerivAt_const (2 : ℂ) q).fun_sub
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasStrictFDerivAt.const_smul (starRingEnd ℂ ω))
  have hinv : HasStrictFDerivAt (fun r : ℂ × ℂ ↦ (2 - starRingEnd ℂ ω * r.1)⁻¹) _ q :=
    (hasStrictDerivAt_inv hq).hasStrictFDerivAt.comp q hden
  have hfun : psi ω = fun r : ℂ × ℂ ↦ (2 * r.2 - ω * r.1) * (2 - starRingEnd ℂ ω * r.1)⁻¹ :=
    funext fun r ↦ by rw [psi_apply, div_eq_mul_inv]
  rw [hfun]
  exact ⟨_, hnum.fun_mul hinv⟩

/-- `psi ω` is complex differentiable on `{q : ℂ × ℂ | 2 - starRingEnd ℂ ω * q.1 ≠ 0}`. -/
theorem differentiableOn_psi (ω : ℂ) :
    DifferentiableOn ℂ (psi ω) {q : ℂ × ℂ | 2 - starRingEnd ℂ ω * q.1 ≠ 0} :=
  fun _ hq ↦ (hasStrictFDerivAt_psi_of_ne ω hq).choose_spec.differentiableAt.differentiableWithinAt

/-- For `‖ω‖ ≤ 1`, `psi ω` is complex differentiable on `Complex.symmetrizedBidisc`. -/
theorem differentiableOn_psi_symmetrizedBidisc {ω : ℂ} (hω : ‖ω‖ ≤ 1) :
    DifferentiableOn ℂ (psi ω) Complex.symmetrizedBidisc :=
  (differentiableOn_psi ω).mono fun _ hq ↦ two_sub_conj_mul_ne_zero_of_mem_symmetrizedBidisc hω hq

/-- For `‖ω‖ ≤ 1`, `psi ω` is complex differentiable and Lipschitz at every point of
`closure Complex.symmetrizedBidisc` other than `(2 * ω, ω ^ 2)`. -/
theorem psi_lipschitzAtBoundary_of_ne {ω : ℂ} (hω : ‖ω‖ ≤ 1) {q : ℂ × ℂ}
    (hq : q ∈ closure Complex.symmetrizedBidisc) (hne : q ≠ (2 * ω, ω ^ 2)) :
    IsLipschitzAtBoundaryPt Complex.symmetrizedBidisc q (psi ω) (psi ω q) := by
  obtain ⟨_, hD⟩ := hasStrictFDerivAt_psi_of_ne ω
    (two_sub_conj_mul_ne_zero_of_mem_closure hω hq hne)
  exact .of_hasStrictFDerivAt Complex.symmetrizedBidisc hD

/-- For `‖ω‖ < 1`, `psi ω` is Lipschitz at every point of `closure Complex.symmetrizedBidisc`. -/
theorem psi_lipschitzAtBoundary_of_norm_lt_one {ω : ℂ} (hω : ‖ω‖ < 1) {q : ℂ × ℂ}
    (hq : q ∈ closure Complex.symmetrizedBidisc) :
    IsLipschitzAtBoundaryPt Complex.symmetrizedBidisc q (psi ω) (psi ω q) := by
  obtain ⟨_, hD⟩ := hasStrictFDerivAt_psi_of_ne ω (two_sub_conj_mul_ne_zero_of_norm_lt_one hω hq)
  exact .of_hasStrictFDerivAt Complex.symmetrizedBidisc hD

/-- Value of `psi 1` at `(1 + ω, ω)` when `ω ≠ 1`. -/
theorem psi_one_one_add {ω : ℂ} (hω : ω ≠ 1) : psi 1 (1 + ω, ω) = -1 := by
  have hden : 2 - (1 + ω) ≠ 0 := fun h0 ↦ hω (by linear_combination -h0)
  simp only [psi_apply, map_one, one_mul]
  rw [div_eq_iff hden]
  ring

/-- Injectivity of `psi u (·, p)` on `Complex.symmetrizedBidisc` for `‖u‖ = 1` and
`p ∈ Metric.ball (0 : ℂ) 1`. -/
theorem psi_eq_psi_imp_fst_eq {u s s' p : ℂ} (hu : ‖u‖ = 1) (hp : p ∈ Metric.ball (0 : ℂ) 1)
    (hs : (s, p) ∈ Complex.symmetrizedBidisc) (hs' : (s', p) ∈ Complex.symmetrizedBidisc)
    (heq : psi u (s', p) = psi u (s, p)) : s' = s := by
  have hden1 := two_sub_conj_mul_ne_zero_of_mem_symmetrizedBidisc hu.le hs
  have hden2 := two_sub_conj_mul_ne_zero_of_mem_symmetrizedBidisc hu.le hs'
  simp only [psi_apply] at heq
  dsimp only at heq hden1 hden2
  rw [div_eq_div_iff hden2 hden1] at heq
  have hfac : 2 * (p * starRingEnd ℂ u - u) * (s' - s) = 0 := by
    linear_combination heq
  have hnz : p * starRingEnd ℂ u - u ≠ 0 := by
    intro h0
    have hnorm := congrArg norm (sub_eq_zero.mp h0)
    rw [norm_mul, Complex.norm_conj, hu, mul_one] at hnorm
    have hlt : ‖p‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hp
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero two_ne_zero hnz))

/-- For `‖ω‖ = 1`, `psi ω` has no limit along `𝓝[Complex.symmetrizedBidisc] (2 * ω, ω ^ 2)`. -/
theorem not_tendsto_psi_two_mul_sq {ω : ℂ} (hω : ‖ω‖ = 1) :
    ¬ ∃ L : ℂ, Tendsto (psi ω) (𝓝[Complex.symmetrizedBidisc] (2 * ω, ω ^ 2)) (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hωc : starRingEnd ℂ ω * ω = 1 := by simp [Complex.conj_mul', hω]
  let θ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have hθ_pos (n : ℕ) : 0 < θ n := by dsimp [θ]; positivity
  have hθ_le (n : ℕ) : θ n ≤ 1 / 2 := by
    dsimp [θ]; rw [div_le_iff₀ (by positivity)]; linarith
  have hθ_tend : Tendsto θ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  -- Sequence 1: radial approach `(2(1 - θ n)ω, (1 - θ n)^2 ω^2)`, where `psi ω → -ω^2`.
  let q₁ : ℕ → ℝ := fun n ↦ 1 - θ n
  let a : ℕ → ℂ × ℂ := fun n ↦ Complex.symmetrizationMap ((q₁ n : ℂ) * ω, (q₁ n : ℂ) * ω)
  have hq₁_pos (n : ℕ) : 0 < q₁ n := by dsimp [q₁]; linarith [hθ_le n]
  have hq₁_lt (n : ℕ) : q₁ n < 1 := by dsimp [q₁]; linarith [hθ_pos n]
  have ha_mem (n : ℕ) : a n ∈ Complex.symmetrizedBidisc := by
    have hm : ((q₁ n : ℂ) * ω) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hq₁_pos n).le, hω, mul_one]
      exact hq₁_lt n
    exact ⟨_, ⟨hm, hm⟩, rfl⟩
  have hq₁_tend : Tendsto q₁ atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub hθ_tend
  have ha_tend : Tendsto a atTop (𝓝[Complex.symmetrizedBidisc] (2 * ω, ω ^ 2)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall ha_mem⟩
    have h1 : Tendsto (fun n : ℕ ↦ (q₁ n : ℂ) * ω) atTop (𝓝 ω) := by
      simpa using ((Complex.continuous_ofReal.tendsto 1).comp hq₁_tend).mul_const ω
    rw [show (2 * ω, ω ^ 2) = (ω + ω, ω * ω) by ext <;> ring, nhds_prod_eq]
    exact (h1.add h1).prodMk (h1.mul h1)
  have hpsi_a : Tendsto (fun n : ℕ ↦ psi ω (a n)) atTop (𝓝 (-ω ^ 2)) := by
    have hlim : Tendsto (fun n : ℕ ↦ -(q₁ n : ℂ) * ω ^ 2) atTop (𝓝 (-ω ^ 2)) := by
      simpa using ((Complex.continuous_ofReal.tendsto 1).comp hq₁_tend).neg.mul_const (ω ^ 2)
    refine hlim.congr fun n ↦ ?_
    have h1q : (1 : ℂ) - (q₁ n : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr (hq₁_lt n)).ne'
    have hden : 2 - starRingEnd ℂ ω * ((q₁ n : ℂ) * ω + (q₁ n : ℂ) * ω) ≠ 0 := by
      rw [show 2 - starRingEnd ℂ ω * ((q₁ n : ℂ) * ω + (q₁ n : ℂ) * ω) =
          2 * (1 - (q₁ n : ℂ) * (starRingEnd ℂ ω * ω)) by ring, hωc, mul_one]
      exact mul_ne_zero two_ne_zero h1q
    simp only [a, Complex.symmetrizationMap_apply, psi_apply]
    rw [eq_div_iff hden]
    calc
      -(q₁ n : ℂ) * ω ^ 2 * (2 - starRingEnd ℂ ω * ((q₁ n : ℂ) * ω + (q₁ n : ℂ) * ω))
        = -2 * (q₁ n : ℂ) * ω ^ 2 + 2 * (q₁ n : ℂ) ^ 2 * ω ^ 2 * (starRingEnd ℂ ω * ω) := by ring
      _ = 2 * ((q₁ n : ℂ) * ω * ((q₁ n : ℂ) * ω)) - ω * ((q₁ n : ℂ) * ω + (q₁ n : ℂ) * ω) := by
          rw [hωc]; ring
  have hL_neg : L = -ω ^ 2 := tendsto_nhds_unique (hL.comp ha_tend) hpsi_a
  -- Sequence 2: tangential approach `r n = 1 - (θ n)^3`, angles `±θ n`, where `psi ω → +ω^2`.
  let r : ℕ → ℝ := fun n ↦ 1 - (θ n) ^ 3
  let b : ℕ → ℂ × ℂ := fun n ↦
    Complex.symmetrizationMap
      ((r n : ℂ) * ω * Complex.exp (Complex.I * (θ n : ℂ)),
        (r n : ℂ) * ω * Complex.exp (-Complex.I * (θ n : ℂ)))
  have hr_pos (n : ℕ) : 0 < r n := by
    have : (θ n) ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ (hθ_pos n).le (hθ_le n) 3
    dsimp [r]; linarith
  have hr_lt (n : ℕ) : r n < 1 := by
    have : 0 < (θ n) ^ 3 := pow_pos (hθ_pos n) 3
    dsimp [r]; linarith
  have hb_mem (n : ℕ) : b n ∈ Complex.symmetrizedBidisc := by
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hr_pos n).le, hω, mul_one,
        show Complex.I * (θ n : ℂ) = ((θ n : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr_lt n
    · rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hr_pos n).le, hω, mul_one,
        show -Complex.I * (θ n : ℂ) = ((-θ n : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr_lt n
  have hb_eq (n : ℕ) :
      b n = (2 * ((r n : ℂ) * (Real.cos (θ n) : ℂ)) * ω, (r n : ℂ) ^ 2 * ω ^ 2) := by
    have hexp : Complex.exp (Complex.I * (θ n : ℂ)) + Complex.exp (-Complex.I * (θ n : ℂ)) =
        2 * (Real.cos (θ n) : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos, mul_comm (θ n : ℂ) Complex.I,
        show -(θ n : ℂ) * Complex.I = -Complex.I * (θ n : ℂ) by ring]
      ring
    have hexp_mul : Complex.exp (Complex.I * (θ n : ℂ)) * Complex.exp (-Complex.I * (θ n : ℂ)) =
        1 := by rw [← Complex.exp_add]; simp
    simp only [b, Complex.symmetrizationMap_apply]
    ext
    · calc
        (r n : ℂ) * ω * Complex.exp (Complex.I * (θ n : ℂ)) +
            (r n : ℂ) * ω * Complex.exp (-Complex.I * (θ n : ℂ))
          = (r n : ℂ) * ω * (Complex.exp (Complex.I * (θ n : ℂ)) +
              Complex.exp (-Complex.I * (θ n : ℂ))) := by ring
        _ = 2 * ((r n : ℂ) * (Real.cos (θ n) : ℂ)) * ω := by rw [hexp]; ring
    · calc
        (r n : ℂ) * ω * Complex.exp (Complex.I * (θ n : ℂ)) *
            ((r n : ℂ) * ω * Complex.exp (-Complex.I * (θ n : ℂ)))
          = (r n : ℂ) ^ 2 * ω ^ 2 * (Complex.exp (Complex.I * (θ n : ℂ)) *
              Complex.exp (-Complex.I * (θ n : ℂ))) := by ring
        _ = (r n : ℂ) ^ 2 * ω ^ 2 := by rw [hexp_mul, mul_one]
  have hr_tend2 : Tendsto r atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub (hθ_tend.pow 3)
  have hb_tend : Tendsto b atTop (𝓝[Complex.symmetrizedBidisc] (2 * ω, ω ^ 2)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hb_mem⟩
    have hcos_r : Tendsto (fun n : ℕ ↦ Real.cos (θ n)) atTop (𝓝 1) := by
      have h := Real.continuous_cos.continuousAt.tendsto.comp hθ_tend
      rw [Function.comp_def, Real.cos_zero] at h
      exact h
    have hcos : Tendsto (fun n : ℕ ↦ (Real.cos (θ n) : ℂ)) atTop (𝓝 1) := by
      have h := (Complex.continuous_ofReal.tendsto 1).comp hcos_r
      rw [Function.comp_def, Complex.ofReal_one] at h
      exact h
    have hr_c : Tendsto (fun n : ℕ ↦ (r n : ℂ)) atTop (𝓝 1) :=
      (Complex.continuous_ofReal.tendsto 1).comp hr_tend2
    have hfst : Tendsto (fun n : ℕ ↦ (b n).1) atTop (𝓝 (2 * ω)) := by
      have h := ((tendsto_const_nhds (x := (2 : ℂ))).mul (hr_c.mul hcos)).mul_const ω
      simp only [mul_one] at h
      exact h.congr fun n ↦ by rw [hb_eq n]
    have hsnd : Tendsto (fun n : ℕ ↦ (b n).2) atTop (𝓝 (ω ^ 2)) := by
      have h := (hr_c.pow 2).mul_const (ω ^ 2)
      simp only [one_pow, one_mul] at h
      exact h.congr fun n ↦ by rw [hb_eq n]
    rw [nhds_prod_eq]
    exact (hfst.prodMk hsnd).congr fun _ ↦ rfl
  have hcos_le (n : ℕ) : Real.cos (θ n) ≤ 1 - 2 / Real.pi ^ 2 * (θ n) ^ 2 := by
    apply Real.cos_le_one_sub_mul_cos_sq
    rw [abs_of_pos (hθ_pos n)]
    exact (hθ_le n).trans (by linarith [Real.two_le_pi])
  have hcos_nn (n : ℕ) : 0 ≤ Real.cos (θ n) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ_pos n],
      by linarith [Real.two_le_pi, hθ_le n]⟩
  have hden_lo (n : ℕ) : 2 / Real.pi ^ 2 * (θ n) ^ 2 ≤ 1 - r n * Real.cos (θ n) := by
    have hrc : r n * Real.cos (θ n) ≤ Real.cos (θ n) :=
      mul_le_of_le_one_left (hcos_nn n) (hr_lt n).le
    linarith [hcos_le n]
  have hden_pos (n : ℕ) : 0 < 1 - r n * Real.cos (θ n) :=
    lt_of_lt_of_le (by positivity) (hden_lo n)
  have hratio_tend :
      Tendsto (fun n : ℕ ↦ (1 - (r n) ^ 2) / (1 - r n * Real.cos (θ n))) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (by simpa using (tendsto_const_nhds (x := Real.pi ^ 2)).mul hθ_tend)
    have hnum_hi : 0 ≤ 1 - (r n) ^ 2 ∧ 1 - (r n) ^ 2 ≤ 2 * (θ n) ^ 3 := by
      have h1 : 1 - (r n) ^ 2 = (θ n) ^ 3 * (2 - (θ n) ^ 3) := by dsimp [r]; ring
      refine ⟨by nlinarith [hr_pos n, hr_lt n], ?_⟩
      rw [h1]; nlinarith [pow_nonneg (hθ_pos n).le 3]
    rw [Real.norm_of_nonneg (div_nonneg hnum_hi.1 (hden_pos n).le)]
    calc
      (1 - (r n) ^ 2) / (1 - r n * Real.cos (θ n))
        ≤ (2 * (θ n) ^ 3) / (2 / Real.pi ^ 2 * (θ n) ^ 2) :=
          div_le_div₀ (by positivity) hnum_hi.2 (by positivity) (hden_lo n)
      _ = Real.pi ^ 2 * θ n := by field_simp [(hθ_pos n).ne', Real.pi_ne_zero]
  have hpsi_b : Tendsto (fun n : ℕ ↦ psi ω (b n)) atTop (𝓝 (ω ^ 2)) := by
    have h1 : Tendsto (fun n : ℕ ↦
        (1 - ((1 - (r n) ^ 2 : ℝ) / (1 - r n * Real.cos (θ n)) : ℂ)) * ω ^ 2)
        atTop (𝓝 (ω ^ 2)) := by
      simpa using (tendsto_const_nhds (x := (1 : ℂ)) |>.sub
        ((Complex.continuous_ofReal.tendsto 0).comp hratio_tend)).mul_const (ω ^ 2)
    refine h1.congr fun n ↦ ?_
    have hden_ne : 1 - r n * Real.cos (θ n) ≠ 0 := (hden_pos n).ne'
    have hcalc_r : (1 - (1 - (r n) ^ 2) / (1 - r n * Real.cos (θ n))) *
        (1 - r n * Real.cos (θ n)) = (r n) ^ 2 - r n * Real.cos (θ n) := by
      field_simp [hden_ne]; ring
    have hcalc : (1 - (((1 - (r n) ^ 2) / (1 - r n * Real.cos (θ n)) : ℝ) : ℂ)) *
        (1 - (r n : ℂ) * (Real.cos (θ n) : ℂ)) =
        (r n : ℂ) ^ 2 - (r n : ℂ) * (Real.cos (θ n) : ℂ) := by
      exact_mod_cast hcalc_r
    have hden_ne_c : (1 : ℂ) - (r n : ℂ) * (Real.cos (θ n) : ℂ) ≠ 0 := by exact_mod_cast hden_ne
    have hden2 : 2 - starRingEnd ℂ ω * (b n).1 ≠ 0 := by
      rw [hb_eq n, show 2 - starRingEnd ℂ ω * (2 * ((r n : ℂ) * (Real.cos (θ n) : ℂ)) * ω) =
          2 * (1 - (r n : ℂ) * (Real.cos (θ n) : ℂ) * (starRingEnd ℂ ω * ω)) by ring,
        hωc, mul_one]
      exact mul_ne_zero two_ne_zero hden_ne_c
    rw [psi_apply, hb_eq n]
    simp only
    rw [eq_div_iff (by simpa [hb_eq n] using hden2)]
    calc
      (1 - ((1 - (r n) ^ 2 : ℝ) / (1 - r n * Real.cos (θ n)) : ℂ)) * ω ^ 2 *
          (2 - starRingEnd ℂ ω * (2 * ((r n : ℂ) * (Real.cos (θ n) : ℂ)) * ω))
        = 2 * ω ^ 2 *
            ((1 - (((1 - (r n) ^ 2) / (1 - r n * Real.cos (θ n)) : ℝ) : ℂ)) *
              (1 - (r n : ℂ) * (Real.cos (θ n) : ℂ) * (starRingEnd ℂ ω * ω))) := by
          push_cast; ring
      _ = 2 * ω ^ 2 * ((r n : ℂ) ^ 2 - (r n : ℂ) * (Real.cos (θ n) : ℂ)) := by
          rw [hωc, mul_one, hcalc]
      _ = 2 * ((r n : ℂ) ^ 2 * ω ^ 2) - ω * (2 * ((r n : ℂ) * (Real.cos (θ n) : ℂ)) * ω) := by
          ring
  have hL_pos : L = ω ^ 2 := tendsto_nhds_unique (hL.comp hb_tend) hpsi_b
  have h2ω : (2 : ℂ) * ω ^ 2 = 0 := by linear_combination hL_pos.symm.trans hL_neg
  have hω0 : ω = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp h2ω).resolve_left two_ne_zero)
  rw [hω0, norm_zero] at hω
  exact zero_ne_one hω

/-- For `‖ω‖ = 1`, `psi ω` is discontinuous at `(2 * ω, ω ^ 2)`. -/
theorem not_continuousAt_psi_two_mul_sq {ω : ℂ} (hω : ‖ω‖ = 1) :
    ¬ ContinuousAt (psi ω) (2 * ω, ω ^ 2) :=
  fun hc ↦ not_tendsto_psi_two_mul_sq hω ⟨psi ω (2 * ω, ω ^ 2),
    hc.tendsto.mono_left nhdsWithin_le_nhds⟩

/-- Negative boundary-Lipschitz witness (`main.tex`, Section 3, lines 398–413): for `‖ω‖ = 1`,
`psi ω` is not Lipschitz at `(2 * ω, ω ^ 2)` relative to `Complex.symmetrizedBidisc` for any
boundary value `c : ℂ`. -/
theorem not_isLipschitzAtBoundaryPt_psi_two_mul_sq {ω : ℂ} (hω : ‖ω‖ = 1) (c : ℂ) :
    ¬ IsLipschitzAtBoundaryPt Complex.symmetrizedBidisc (2 * ω, ω ^ 2) (psi ω) c :=
  fun hlip ↦ not_tendsto_psi_two_mul_sq hω ⟨c, hlip.tendsto⟩

/-- **Agler–Young universal Carathéodory characterization of `Complex.symmetrizedBidisc`**
(`main.tex`, Section 3, lines 391–396): a pair `q = (s, p) ∈ ℂ × ℂ` belongs to
`Complex.symmetrizedBidisc` if and only if for every unimodular `ω` (`‖ω‖ = 1`),
`2 - starRingEnd ℂ ω * q.1 ≠ 0` and `psi ω q ∈ Metric.ball (0 : ℂ) 1`. -/
theorem mem_symmetrizedBidisc_iff_psi {q : ℂ × ℂ} :
    q ∈ Complex.symmetrizedBidisc ↔
      ∀ ω : ℂ, ‖ω‖ = 1 → 2 - starRingEnd ℂ ω * q.1 ≠ 0 ∧ psi ω q ∈ Metric.ball (0 : ℂ) 1 := by
  refine ⟨fun hq ω hω ↦ ⟨two_sub_conj_mul_ne_zero_of_mem_symmetrizedBidisc hω.le hq,
    psi_mem_ball_of_mem_symmetrizedBidisc hω.le hq⟩, fun hall ↦ ?_⟩
  rcases q with ⟨s, p⟩
  rw [Complex.mem_symmetrizedBidisc_iff]
  let w : ℂ := s - starRingEnd ℂ s * p
  have hpos_for (ω : ℂ) (hω : ‖ω‖ = 1) : 0 < 1 - ‖p‖ ^ 2 - (starRingEnd ℂ ω * w).re := by
    obtain ⟨hden, hball⟩ := hall ω hω
    have hden_pos : 0 < ‖2 - starRingEnd ℂ ω * s‖ := norm_pos_iff.mpr hden
    have hlt : ‖2 * p - ω * s‖ < ‖2 - starRingEnd ℂ ω * s‖ := by
      rw [Metric.mem_ball, dist_zero_right, psi_apply, norm_div] at hball
      exact (div_lt_one hden_pos).mp hball
    have hsq : 0 < ‖2 - starRingEnd ℂ ω * s‖ ^ 2 - ‖2 * p - ω * s‖ ^ 2 := by
      nlinarith [norm_nonneg (2 * p - ω * s)]
    rw [norm_sq_two_sub_conj_sub] at hsq
    linarith
  by_cases hw : w = 0
  · have h1 := hpos_for 1 norm_one
    rw [hw, mul_zero, Complex.zero_re, sub_zero] at h1
    change ‖w‖ < 1 - ‖p‖ ^ 2
    rw [hw, norm_zero]
    exact h1
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let ω₀ : ℂ := w / (‖w‖ : ℂ)
    have hω₀ : ‖ω₀‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hw_pos.le, div_self hw_pos.ne']
    have hre : (starRingEnd ℂ ω₀ * w).re = ‖w‖ := by
      have hmul : starRingEnd ℂ ω₀ * w = (‖w‖ : ℂ) := by
        dsimp only [ω₀]
        rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul',
          div_eq_iff (Complex.ofReal_ne_zero.mpr hw_pos.ne')]
        ring
      rw [hmul, Complex.ofReal_re]
    have h1 := hpos_for ω₀ hω₀
    rw [hre] at h1
    change ‖w‖ < 1 - ‖p‖ ^ 2
    linarith

end UniversalCaratheodory

/-! ### Section 3: The royal geodesic and its left inverses -/

section RoyalGeodesic

/-- The royal geodesic $z \mapsto (2z, z^2)$ in `Complex.symmetrizedBidisc`. -/
def royalGeodesic (z : ℂ) : ℂ × ℂ := (2 * z, z ^ 2)

/-- Defining formula for `royalGeodesic`. -/
theorem royalGeodesic_def (z : ℂ) : royalGeodesic z = (2 * z, z ^ 2) := rfl

/-- Evaluation of `royalGeodesic`. -/
@[simp]
theorem royalGeodesic_apply (z : ℂ) : royalGeodesic z = (2 * z, z ^ 2) := rfl

/-- `royalGeodesic` maps `Metric.ball (0 : ℂ) 1` into `Complex.symmetrizedBidisc`. -/
theorem royalGeodesic_mapsTo :
    Set.MapsTo royalGeodesic (Metric.ball (0 : ℂ) 1) Complex.symmetrizedBidisc := by
  intro z hz
  refine ⟨(z, z), ⟨hz, hz⟩, ?_⟩
  simp only [Complex.symmetrizationMap_apply, royalGeodesic_apply]
  ext <;> ring

/-- `royalGeodesic` is entire complex differentiable. -/
theorem differentiable_royalGeodesic : Differentiable ℂ royalGeodesic := by
  unfold royalGeodesic
  fun_prop

/-- `royalGeodesic` is Lipschitz at every point `z₀ : ℂ` relative to `Metric.ball (0 : ℂ) 1`. -/
theorem royalGeodesic_lipschitzAtBoundary (z₀ : ℂ) :
    IsLipschitzAtBoundaryPt (Metric.ball (0 : ℂ) 1) z₀ royalGeodesic (royalGeodesic z₀) :=
  .of_differentiableOn_nhds _ differentiable_royalGeodesic.differentiableOn univ_mem

/-- For `‖ω‖ = 1` and `z ≠ ω`, `psi ω (royalGeodesic z) = -ω * z`. -/
theorem psi_royalGeodesic_of_norm_eq_one {ω : ℂ} (hω : ‖ω‖ = 1) {z : ℂ} (hz : z ≠ ω) :
    psi ω (royalGeodesic z) = -ω * z := by
  have hωc : starRingEnd ℂ ω * ω = 1 := by simp [Complex.conj_mul', hω]
  have hden : 2 - starRingEnd ℂ ω * (2 * z) ≠ 0 := by
    intro h0
    apply hz
    have h1 : 1 - starRingEnd ℂ ω * z = 0 := by linear_combination h0 / 2
    have hωc2 : ω * starRingEnd ℂ ω = 1 := by rw [mul_comm]; exact hωc
    have h3 : ω - z = 0 := by
      calc
        ω - z = ω * 1 - (ω * starRingEnd ℂ ω) * z := by rw [hωc2, one_mul, mul_one]
        _ = ω * (1 - starRingEnd ℂ ω * z) := by ring
        _ = 0 := by rw [h1, mul_zero]
    exact (sub_eq_zero.mp h3).symm
  simp only [psi_apply, royalGeodesic_apply]
  rw [div_eq_iff hden]
  symm
  calc
    -ω * z * (2 - starRingEnd ℂ ω * (2 * z))
      = 2 * z ^ 2 * (ω * starRingEnd ℂ ω) - ω * (2 * z) := by ring
    _ = 2 * z ^ 2 - ω * (2 * z) := by rw [mul_comm ω _, hωc, mul_one]

/-- Every rotated function `q ↦ (-starRingEnd ℂ ω) * psi ω q` (`‖ω‖ = 1`) is a left inverse to
`royalGeodesic` on `Complex.symmetrizedBidisc`. -/
theorem royalGeodesic_isLeftInverse_of_norm_eq_one {ω : ℂ} (hω : ‖ω‖ = 1) :
    IsLeftInverse Complex.symmetrizedBidisc royalGeodesic
      (fun q ↦ (-starRingEnd ℂ ω) * psi ω q) := by
  refine ⟨(differentiableOn_psi_symmetrizedBidisc hω.le).const_mul _, ?_, fun z hz ↦ ?_⟩
  · intro q hq
    rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_neg, Complex.norm_conj, hω, one_mul]
    simpa [Metric.mem_ball, dist_zero_right] using psi_mem_ball_of_mem_symmetrizedBidisc hω.le hq
  · have hzne : z ≠ ω := fun h ↦ by
      rw [Metric.mem_ball, dist_zero_right, h, hω] at hz
      exact lt_irrefl 1 hz
    dsimp only
    rw [psi_royalGeodesic_of_norm_eq_one hω hzne]
    have hωc : starRingEnd ℂ ω * ω = 1 := by simp [Complex.conj_mul', hω]
    calc
      -starRingEnd ℂ ω * (-ω * z) = (starRingEnd ℂ ω * ω) * z := by ring
      _ = z := by rw [hωc, one_mul]

/-- `psi (-1)` is a left inverse to `royalGeodesic` on `Complex.symmetrizedBidisc`. -/
theorem royalGeodesic_isLeftInverse_neg_one :
    IsLeftInverse Complex.symmetrizedBidisc royalGeodesic (psi (-1)) := by
  simpa only [map_neg, map_one, neg_neg, one_mul] using
    royalGeodesic_isLeftInverse_of_norm_eq_one (ω := -1) (by simp)

/-- `fun q ↦ Complex.I * psi Complex.I q` is a left inverse to `royalGeodesic` on
`Complex.symmetrizedBidisc`. -/
theorem royalGeodesic_isLeftInverse_I :
    IsLeftInverse Complex.symmetrizedBidisc royalGeodesic
      (fun q ↦ Complex.I * psi Complex.I q) := by
  simpa only [Complex.conj_I, neg_neg] using
    royalGeodesic_isLeftInverse_of_norm_eq_one (ω := Complex.I) (by simp)

/-- For `‖ω‖ < 1`, `psi ω ∘ royalGeodesic` is not biholomorphic from `Metric.ball (0 : ℂ) 1` onto
itself. -/
theorem psi_royalGeodesic_not_biholomorphic_of_norm_lt_one {ω : ℂ} (hω : ‖ω‖ < 1) :
    ¬ Complex.IsBiholomorphicOn (psi ω ∘ royalGeodesic)
      (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
  intro h
  rw [Complex.isBiholomorphicOn_iff] at h
  by_cases h0 : ω = 0
  · subst h0
    have hhalf : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]; norm_num
    have hnhalf : (-1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]; norm_num
    have heq : (psi 0 ∘ royalGeodesic) (1 / 2) = (psi 0 ∘ royalGeodesic) (-1 / 2) := by
      simp [psi_apply, royalGeodesic_apply]; norm_num
    have hinj := h.2.1.injOn hhalf hnhalf heq
    norm_num at hinj
  · have hmem0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
    have hmemω : ω ∈ Metric.ball (0 : ℂ) 1 := by rwa [Metric.mem_ball, dist_zero_right]
    have heq : (psi ω ∘ royalGeodesic) 0 = (psi ω ∘ royalGeodesic) ω := by
      simp [psi_apply, royalGeodesic_apply, show 2 * ω ^ 2 - ω * (2 * ω) = 0 by ring]
    exact h0 (h.2.1.injOn hmem0 hmemω heq).symm

/-- `royalGeodesic` is a complex geodesic in `Complex.symmetrizedBidisc`. -/
theorem royalGeodesic_isComplexGeodesic :
    IsComplexGeodesic Complex.symmetrizedBidisc royalGeodesic :=
  ⟨differentiable_royalGeodesic.differentiableOn, royalGeodesic_mapsTo,
    psi (-1), royalGeodesic_isLeftInverse_neg_one⟩

/-- **Remark 3.2 (Left inverses of `royalGeodesic` among `{psi ω | ‖ω‖ ≤ 1}`)**: for `‖ω‖ ≤ 1`,
`psi ω` is a left inverse up to disc automorphism to `royalGeodesic` if and only if `‖ω‖ = 1`. -/
theorem psi_royalGeodesic_isLeftInverseUpToAut_iff {ω : ℂ} (hω : ‖ω‖ ≤ 1) :
    IsLeftInverseUpToAut Complex.symmetrizedBidisc royalGeodesic (psi ω) ↔ ‖ω‖ = 1 := by
  refine ⟨fun h ↦ hω.eq_or_lt.resolve_right fun hlt ↦
    psi_royalGeodesic_not_biholomorphic_of_norm_lt_one hlt h.2.2, fun h1 ↦ ?_⟩
  refine ⟨differentiableOn_psi_symmetrizedBidisc h1.le, psi_mapsTo_ball h1.le, ?_⟩
  have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [h1]; exact one_ne_zero)
  have hrot_maps : Set.MapsTo (fun z : ℂ ↦ (-starRingEnd ℂ ω) * z)
      (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
    simpa [Metric.mem_ball, dist_zero_right, norm_mul, h1] using hz
  have hf_diff : DifferentiableOn ℂ (psi ω ∘ royalGeodesic) (Metric.ball (0 : ℂ) 1) :=
    (differentiableOn_psi_symmetrizedBidisc h1.le).comp
      differentiable_royalGeodesic.differentiableOn royalGeodesic_mapsTo
  have hf_maps : Set.MapsTo (psi ω ∘ royalGeodesic)
      (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    (psi_mapsTo_ball h1.le).comp royalGeodesic_mapsTo
  have hωc : starRingEnd ℂ ω * ω = 1 := by simp [Complex.conj_mul', h1]
  refine Complex.IsBiholomorphicOn.of_inv hf_diff
    (((differentiable_const (-starRingEnd ℂ ω)).mul differentiable_id).differentiableOn)
    hf_maps hrot_maps
    (fun z hz ↦ (royalGeodesic_isLeftInverse_of_norm_eq_one h1).2.2 z hz)
    (fun w hw ↦ ?_)
  have hw' : (-starRingEnd ℂ ω) * w ∈ Metric.ball (0 : ℂ) 1 := hrot_maps hw
  have hne : (-starRingEnd ℂ ω) * w ≠ ω := fun heq ↦ by
    rw [Metric.mem_ball, dist_zero_right, heq, h1] at hw'
    exact lt_irrefl 1 hw'
  change psi ω (royalGeodesic ((-starRingEnd ℂ ω) * w)) = w
  rw [psi_royalGeodesic_of_norm_eq_one h1 hne]
  calc
    -ω * (-starRingEnd ℂ ω * w) = (ω * starRingEnd ℂ ω) * w := by ring
    _ = w := by rw [mul_comm ω _, hωc, one_mul]

/-- The boundary trace of `royalGeodesic` on `Metric.sphere (0 : ℂ) 1` lies in
`symmetrizedBidiscShilovBoundary`. -/
theorem royalGeodesic_mem_shilov {z : ℂ} (hz : ‖z‖ = 1) :
    royalGeodesic z ∈ symmetrizedBidiscShilovBoundary := by
  rw [mem_symmetrizedBidiscShilovBoundary_iff]
  refine ⟨z, z, hz, hz, ?_⟩
  simp only [royalGeodesic_apply]
  ext <;> ring

end RoyalGeodesic

/-! ### Section 4: Flat geodesics and explicit boundary-Lipschitz left inverses -/

section FlatGeodesic

/-- Flat geodesic $z \mapsto (\beta + \bar{\beta} z, z)$ for `β ∈ ball 0 1`. -/
def flatGeodesic (β z : ℂ) : ℂ × ℂ := (β + starRingEnd ℂ β * z, z)

/-- Defining formula for `flatGeodesic`. -/
theorem flatGeodesic_def (β z : ℂ) : flatGeodesic β z = (β + starRingEnd ℂ β * z, z) := rfl

/-- Evaluation of `flatGeodesic`. -/
@[simp]
theorem flatGeodesic_apply (β z : ℂ) : flatGeodesic β z = (β + starRingEnd ℂ β * z, z) := rfl

/-- For `β ∈ Metric.ball (0 : ℂ) 1`, `flatGeodesic β` maps `Metric.ball (0 : ℂ) 1` into
`Complex.symmetrizedBidisc`. -/
theorem flatGeodesic_mapsTo {β : ℂ} (hβ : β ∈ Metric.ball (0 : ℂ) 1) :
    Set.MapsTo (flatGeodesic β) (Metric.ball (0 : ℂ) 1) Complex.symmetrizedBidisc := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hβ hz
  rw [flatGeodesic_apply, Complex.mem_symmetrizedBidisc_iff]
  have hid : (β + starRingEnd ℂ β * z) - starRingEnd ℂ (β + starRingEnd ℂ β * z) * z =
      β * (1 - ((‖z‖ ^ 2 : ℝ) : ℂ)) := by
    rw [map_add, map_mul, starRingEnd_self_apply]
    have hmul : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      simpa using Complex.conj_mul' z
    calc
      (β + starRingEnd ℂ β * z) - (starRingEnd ℂ β + β * starRingEnd ℂ z) * z
        = β * (1 - starRingEnd ℂ z * z) := by ring
      _ = β * (1 - ((‖z‖ ^ 2 : ℝ) : ℂ)) := by rw [hmul]
  have h1 : 0 < 1 - ‖z‖ ^ 2 := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hz two_ne_zero)
  rw [hid, norm_mul, show (1 : ℂ) - ((‖z‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg h1.le]
  exact mul_lt_of_lt_one_left h1 hβ

/-- `flatGeodesic β` is entire complex differentiable. -/
theorem differentiable_flatGeodesic (β : ℂ) : Differentiable ℂ (flatGeodesic β) := by
  unfold flatGeodesic
  fun_prop

/-- `flatGeodesic β` is Lipschitz at every point `z₀ : ℂ` relative to `Metric.ball (0 : ℂ) 1`. -/
theorem flatGeodesic_lipschitzAtBoundary (β z₀ : ℂ) :
    IsLipschitzAtBoundaryPt (Metric.ball (0 : ℂ) 1) z₀ (flatGeodesic β) (flatGeodesic β z₀) :=
  .of_differentiableOn_nhds _ (differentiable_flatGeodesic β).differentiableOn univ_mem

/-- Möbius factorization of `psi ω ∘ flatGeodesic β`: for `‖ω‖ ≤ 1` and `β ∈ ball 0 1`,
`psi ω (flatGeodesic β z) = ξ * ((z - c) / (1 - conj c * z))` with `‖ξ‖ = 1` and `‖c‖ < 1`. -/
theorem psi_flatGeodesic_eq_moebius {ω β : ℂ} (hω : ‖ω‖ ≤ 1) (hβ : β ∈ Metric.ball (0 : ℂ) 1) :
    let ξ : ℂ := (2 - ω * starRingEnd ℂ β) / (2 - starRingEnd ℂ ω * β)
    let c : ℂ := (ω * β) / (2 - ω * starRingEnd ℂ β)
    ‖ξ‖ = 1 ∧ ‖c‖ < 1 ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → psi ω (flatGeodesic β z) = ξ * ((z - c) / (1 - starRingEnd ℂ c * z)) := by
  rw [Metric.mem_ball, dist_zero_right] at hβ
  have hu_lt : ‖ω * starRingEnd ℂ β‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) hω).trans_lt hβ
  have hu_ne : 2 - ω * starRingEnd ℂ β ≠ 0 := fun h0 ↦ by
    have h2 := congrArg norm (sub_eq_zero.mp h0)
    rw [Complex.norm_ofNat] at h2
    linarith
  have huc_eq : starRingEnd ℂ (2 - ω * starRingEnd ℂ β) = 2 - starRingEnd ℂ ω * β := by
    simp [map_ofNat]
  have huc_ne : 2 - starRingEnd ℂ ω * β ≠ 0 := by
    rw [← huc_eq]; exact fun h0 ↦ hu_ne (by simpa using congrArg (starRingEnd ℂ) h0)
  have hc_lt : ‖(ω * β) / (2 - ω * starRingEnd ℂ β)‖ < 1 := by
    have hdiff : ‖2 - ω * starRingEnd ℂ β‖ ^ 2 - ‖ω * β‖ ^ 2 =
        4 * (1 - (ω * starRingEnd ℂ β).re) := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.re_ofNat, Complex.im_ofNat]
      ring
    have hre : (ω * starRingEnd ℂ β).re < 1 := (Complex.re_le_norm _).trans_lt hu_lt
    have hpos : 0 < ‖2 - ω * starRingEnd ℂ β‖ ^ 2 - ‖ω * β‖ ^ 2 := by rw [hdiff]; linarith
    have hlt : ‖ω * β‖ < ‖2 - ω * starRingEnd ℂ β‖ :=
      (abs_lt_of_sq_lt_sq' (by linarith) (norm_pos_iff.mpr hu_ne).le).2
    rw [norm_div]
    exact (div_lt_one (norm_pos_iff.mpr hu_ne)).mpr hlt
  have hξ_norm : ‖(2 - ω * starRingEnd ℂ β) / (2 - starRingEnd ℂ ω * β)‖ = 1 := by
    rw [norm_div, ← huc_eq, Complex.norm_conj, div_self (norm_pos_iff.mpr hu_ne).ne']
  refine ⟨hξ_norm, hc_lt, fun z hz ↦ ?_⟩
  let ξ : ℂ := (2 - ω * starRingEnd ℂ β) / (2 - starRingEnd ℂ ω * β)
  let c : ℂ := (ω * β) / (2 - ω * starRingEnd ℂ β)
  have hden_c : 1 - starRingEnd ℂ c * z ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz hc_lt
  have hcc : starRingEnd ℂ c = (starRingEnd ℂ ω * starRingEnd ℂ β) / (2 - starRingEnd ℂ ω * β) := by
    simp [c, huc_eq]
  have heq : 2 - starRingEnd ℂ ω * (β + starRingEnd ℂ β * z) =
      (2 - starRingEnd ℂ ω * β) * (1 - starRingEnd ℂ c * z) := by
    rw [hcc, mul_sub, mul_one, ← mul_assoc, mul_div_cancel₀ _ huc_ne]
    ring
  rw [psi_apply, flatGeodesic_apply, heq, mul_div_assoc',
    div_eq_div_iff (mul_ne_zero huc_ne hden_c) hden_c]
  suffices 2 * z - ω * (β + starRingEnd ℂ β * z) = ξ * (z - c) * (2 - starRingEnd ℂ ω * β) by
    rw [this]; ring
  dsimp only [ξ, c]
  rw [mul_right_comm ((2 - ω * starRingEnd ℂ β) / (2 - starRingEnd ℂ ω * β)) _
      (2 - starRingEnd ℂ ω * β),
    div_mul_cancel₀ _ huc_ne, mul_sub, mul_div_cancel₀ _ hu_ne]
  ring

private lemma flatGeodesic_moebius_inv_aux {ω β : ℂ} (hω : ‖ω‖ ≤ 1)
    (hβ : β ∈ Metric.ball (0 : ℂ) 1) :
    let ξ : ℂ := (2 - ω * starRingEnd ℂ β) / (2 - starRingEnd ℂ ω * β)
    let c : ℂ := (ω * β) / (2 - ω * starRingEnd ℂ β)
    let g : ℂ → ℂ := fun w ↦
      (starRingEnd ℂ ξ * w - (-c)) / (1 - starRingEnd ℂ (-c) * (starRingEnd ℂ ξ * w))
    DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) ∧
    Set.MapsTo g (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) ∧
    Set.LeftInvOn g (psi ω ∘ flatGeodesic β) (Metric.ball (0 : ℂ) 1) ∧
    Set.RightInvOn g (psi ω ∘ flatGeodesic β) (Metric.ball (0 : ℂ) 1) ∧
    (∀ w ∈ Metric.closedBall (0 : ℂ) 1,
      DifferentiableAt ℂ g w ∧ IsLipschitzAtBoundaryPt (Metric.ball (0 : ℂ) 1) w g (g w)) := by
  obtain ⟨hξ_norm, hc_lt, hmob⟩ := psi_flatGeodesic_eq_moebius hω hβ
  set ξ : ℂ := (2 - ω * starRingEnd ℂ β) / (2 - starRingEnd ℂ ω * β)
  set c : ℂ := (ω * β) / (2 - ω * starRingEnd ℂ β)
  let g : ℂ → ℂ := fun w ↦
    (starRingEnd ℂ ξ * w - (-c)) / (1 - starRingEnd ℂ (-c) * (starRingEnd ℂ ξ * w))
  have hrot_maps : Set.MapsTo (fun w : ℂ ↦ starRingEnd ℂ ξ * w)
      (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
    simpa [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_conj, hξ_norm] using hw
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) :=
    (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one (a := -c)
      (by simpa using hc_lt)).comp
      (differentiable_const _ |>.mul differentiable_id).differentiableOn hrot_maps
  have hg_maps : Set.MapsTo g (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (a := -c)
      (by simpa using hc_lt)).comp hrot_maps
  have hξc : starRingEnd ℂ ξ * ξ = 1 := by simp [Complex.conj_mul', hξ_norm]
  have hleft : Set.LeftInvOn g (psi ω ∘ flatGeodesic β) (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    have hz_le : ‖z‖ ≤ 1 := (by simpa [Metric.mem_ball, dist_zero_right] using hz : ‖z‖ < 1).le
    rw [Function.comp_apply, hmob z hz_le]
    have hmul : starRingEnd ℂ ξ * (ξ * ((z - c) / (1 - starRingEnd ℂ c * z))) =
        (z - c) / (1 - starRingEnd ℂ c * z) := by rw [← mul_assoc, hξc, one_mul]
    simp only [g, hmul]
    exact TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hc_lt hz
  have hright : Set.RightInvOn g (psi ω ∘ flatGeodesic β) (Metric.ball (0 : ℂ) 1) := by
    intro w hw
    have hw_le : ‖g w‖ ≤ 1 :=
      (by simpa [Metric.mem_ball, dist_zero_right] using hg_maps hw : ‖g w‖ < 1).le
    rw [Function.comp_apply, hmob (g w) hw_le]
    have hinv := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one (a := -c)
      (by simpa using hc_lt) (hrot_maps hw)
    simp only [map_neg, neg_neg, sub_neg_eq_add] at hinv
    have hg_eq : (g w - c) / (1 - starRingEnd ℂ c * g w) = starRingEnd ℂ ξ * w := by
      simpa [g, sub_neg_eq_add, map_neg] using hinv
    rw [hg_eq, ← mul_assoc, show ξ * starRingEnd ℂ ξ = 1 by rw [mul_comm]; exact hξc, one_mul]
  refine ⟨hg_diff, hg_maps, hleft, hright, fun w hw ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hw
  have hden_ne : 1 - starRingEnd ℂ (-c) * (starRingEnd ℂ ξ * w) ≠ 0 := by
    have hnorm : ‖starRingEnd ℂ ξ * w‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_conj, hξ_norm, one_mul]; exact hw
    exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hnorm
      (by simpa using hc_lt)
  have hnum_s : HasStrictDerivAt (fun x : ℂ ↦ starRingEnd ℂ ξ * x - (-c)) (starRingEnd ℂ ξ) w := by
    convert ((hasStrictDerivAt_const w (starRingEnd ℂ ξ)).fun_mul
      (hasStrictDerivAt_id w)).fun_sub (hasStrictDerivAt_const w (-c)) using 1
    · simp only [id_eq]
    · simp only [id_eq]; ring
  have hden_s : HasStrictDerivAt (fun x : ℂ ↦ 1 - starRingEnd ℂ (-c) * (starRingEnd ℂ ξ * x))
      (-(starRingEnd ℂ (-c) * starRingEnd ℂ ξ)) w := by
    convert (hasStrictDerivAt_const w (1 : ℂ)).fun_sub
      ((hasStrictDerivAt_const w (starRingEnd ℂ (-c))).fun_mul
        ((hasStrictDerivAt_const w (starRingEnd ℂ ξ)).fun_mul (hasStrictDerivAt_id w))) using 1
    · simp only [id_eq]
    · simp only [id_eq]; ring
  let hsF := HasStrictDerivAt.hasStrictFDerivAt (hnum_s.fun_div hden_s hden_ne)
  exact ⟨hsF.differentiableAt, .of_hasStrictFDerivAt (Metric.ball (0 : ℂ) 1) hsF⟩

/-- For `β ∈ Metric.ball (0 : ℂ) 1` and `‖ω‖ ≤ 1`, `psi ω ∘ flatGeodesic β` is a biholomorphism
from `Metric.ball (0 : ℂ) 1` onto itself. -/
theorem psi_flatGeodesic_isBiholomorphicOn {ω β : ℂ} (hω : ‖ω‖ ≤ 1)
    (hβ : β ∈ Metric.ball (0 : ℂ) 1) :
    Complex.IsBiholomorphicOn (psi ω ∘ flatGeodesic β)
      (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
  obtain ⟨hg_diff, hg_maps, hleft, hright, -⟩ := flatGeodesic_moebius_inv_aux hω hβ
  have hf_diff : DifferentiableOn ℂ (psi ω ∘ flatGeodesic β) (Metric.ball (0 : ℂ) 1) :=
    (differentiableOn_psi_symmetrizedBidisc hω).comp
      (differentiable_flatGeodesic β).differentiableOn (flatGeodesic_mapsTo hβ)
  have hf_maps : Set.MapsTo (psi ω ∘ flatGeodesic β) (Metric.ball (0 : ℂ) 1)
      (Metric.ball (0 : ℂ) 1) := (psi_mapsTo_ball hω).comp (flatGeodesic_mapsTo hβ)
  exact .of_inv hf_diff hg_diff hf_maps hg_maps hleft hright

/-- Explicit holomorphic inverse `g` to `psi 1 ∘ flatGeodesic β` on `Metric.ball (0 : ℂ) 1`
which extends holomorphically across `Metric.closedBall (0 : ℂ) 1` and maps
`-1 = psi 1 (1 + ω, ω)` to `ω` when `β + starRingEnd ℂ β * ω = 1 + ω`. -/
theorem exists_flatGeodesic_inv_psi_one {β : ℂ} (hβ : β ∈ Metric.ball (0 : ℂ) 1) :
    ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) ∧
      Set.MapsTo g (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) ∧
      Set.LeftInvOn g (psi 1 ∘ flatGeodesic β) (Metric.ball (0 : ℂ) 1) ∧
      Set.RightInvOn g (psi 1 ∘ flatGeodesic β) (Metric.ball (0 : ℂ) 1) ∧
      (∀ w ∈ Metric.closedBall (0 : ℂ) 1,
        DifferentiableAt ℂ g w ∧ IsLipschitzAtBoundaryPt (Metric.ball (0 : ℂ) 1) w g (g w)) ∧
      (∀ ω : ℂ, ‖ω‖ = 1 → ω ≠ 1 → β + starRingEnd ℂ β * ω = 1 + ω →
        psi 1 (1 + ω, ω) = -1 ∧ g (-1) = ω) := by
  obtain ⟨hg_diff, hg_maps, hleft, hright, hg_reg⟩ :=
    flatGeodesic_moebius_inv_aux (ω := 1) (by simp) hβ
  set ξ : ℂ := (2 - 1 * starRingEnd ℂ β) / (2 - starRingEnd ℂ 1 * β)
  set c : ℂ := (1 * β) / (2 - 1 * starRingEnd ℂ β)
  let g : ℂ → ℂ := fun w ↦
    (starRingEnd ℂ ξ * w - (-c)) / (1 - starRingEnd ℂ (-c) * (starRingEnd ℂ ξ * w))
  refine ⟨g, hg_diff, hg_maps, hleft, hright, hg_reg, fun ω _ hω_ne hβω ↦ ?_⟩
  refine ⟨psi_one_one_add hω_ne, ?_⟩
  have hβ_lt : ‖β‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hβ
  have h2β : 2 - starRingEnd ℂ β ≠ 0 := fun h0 ↦ by
    have h2 := congrArg norm (sub_eq_zero.mp h0)
    rw [Complex.norm_ofNat, Complex.norm_conj] at h2; linarith
  have h2β' : 2 - β ≠ 0 := fun h0 ↦ by
    have h2 := congrArg norm (sub_eq_zero.mp h0)
    rw [Complex.norm_ofNat] at h2; linarith
  have hξ_norm : ‖ξ‖ = 1 := (psi_flatGeodesic_eq_moebius (ω := 1) (by simp) hβ).1
  have hc_lt : ‖c‖ < 1 := (psi_flatGeodesic_eq_moebius (ω := 1) (by simp) hβ).2.1
  have hden_g : 1 - starRingEnd ℂ (-c) * (starRingEnd ℂ ξ * (-1)) ≠ 0 := by
    have hnorm : ‖starRingEnd ℂ ξ * (-1)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_conj, hξ_norm, norm_neg, norm_one, mul_one]
    exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hnorm
      (by simpa using hc_lt)
  have hc_eq : c = β / (2 - starRingEnd ℂ β) := by simp [c]
  have hξc_eq : starRingEnd ℂ ξ = (2 - β) / (2 - starRingEnd ℂ β) := by simp [ξ, map_ofNat]
  have hcc_eq : starRingEnd ℂ c = starRingEnd ℂ β / (2 - β) := by simp [c, map_ofNat]
  dsimp only [g]
  rw [div_eq_iff hden_g, map_neg, neg_mul]
  simp only [sub_neg_eq_add]
  rw [hξc_eq, hcc_eq, hc_eq]
  have hω_rel : β - 1 = ω * (1 - starRingEnd ℂ β) := by linear_combination hβω
  have hL : (2 - β) / (2 - starRingEnd ℂ β) * -1 + β / (2 - starRingEnd ℂ β) =
      2 * (β - 1) / (2 - starRingEnd ℂ β) := by
    rw [mul_neg_one, ← neg_div, ← add_div]
    congr 1; ring
  have hR : 1 + starRingEnd ℂ β / (2 - β) * ((2 - β) / (2 - starRingEnd ℂ β) * -1) =
      2 * (1 - starRingEnd ℂ β) / (2 - starRingEnd ℂ β) := by
    rw [eq_div_iff h2β, add_mul, one_mul]
    have hterm : starRingEnd ℂ β / (2 - β) * ((2 - β) / (2 - starRingEnd ℂ β) * -1) *
        (2 - starRingEnd ℂ β) = -starRingEnd ℂ β := by
      calc
        starRingEnd ℂ β / (2 - β) * ((2 - β) / (2 - starRingEnd ℂ β) * -1) *
            (2 - starRingEnd ℂ β)
          = -(starRingEnd ℂ β / (2 - β) * ((2 - β) / (2 - starRingEnd ℂ β) *
              (2 - starRingEnd ℂ β))) := by ring
        _ = -(starRingEnd ℂ β / (2 - β) * (2 - β)) := by rw [div_mul_cancel₀ _ h2β]
        _ = -starRingEnd ℂ β := by rw [div_mul_cancel₀ _ h2β']
    rw [hterm]; ring
  rw [hL, hR, hω_rel]
  ring

/-- **Remark 3.2 (Left inverses of `flatGeodesic`)**: for every `‖ω‖ ≤ 1` and
`β ∈ Metric.ball (0 : ℂ) 1`, `psi ω` is a left inverse up to disc automorphism to
`flatGeodesic β` on `Complex.symmetrizedBidisc`. -/
theorem psi_flatGeodesic_isLeftInverseUpToAut {ω β : ℂ} (hω : ‖ω‖ ≤ 1)
    (hβ : β ∈ Metric.ball (0 : ℂ) 1) :
    IsLeftInverseUpToAut Complex.symmetrizedBidisc (flatGeodesic β) (psi ω) :=
  ⟨differentiableOn_psi_symmetrizedBidisc hω, psi_mapsTo_ball hω,
    psi_flatGeodesic_isBiholomorphicOn hω hβ⟩

/-- For every `β ∈ Metric.ball (0 : ℂ) 1`, `flatGeodesic β` is a complex geodesic in
`Complex.symmetrizedBidisc`. -/
theorem flatGeodesic_isComplexGeodesic {β : ℂ} (hβ : β ∈ Metric.ball (0 : ℂ) 1) :
    IsComplexGeodesic Complex.symmetrizedBidisc (flatGeodesic β) := by
  rw [isComplexGeodesic_iff_exists_isLeftInverseUpToAut]
  exact ⟨(differentiable_flatGeodesic β).differentiableOn, flatGeodesic_mapsTo hβ,
    psi 0, psi_flatGeodesic_isLeftInverseUpToAut (by simp) hβ⟩

/-- No flat geodesic touches the royal boundary point `(2, 1)` on `Metric.closedBall (0 : ℂ) 1`
(`main.tex`, Section 3, line 461). -/
theorem flatGeodesic_ne_two_one {β z : ℂ} (hβ : β ∈ Metric.ball (0 : ℂ) 1) (hz : ‖z‖ ≤ 1) :
    flatGeodesic β z ≠ (2, 1) := by
  intro heq
  have hβ_lt : ‖β‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hβ
  have hfst : β + starRingEnd ℂ β * z = 2 := congrArg Prod.fst heq
  have hnorm : (2 : ℝ) ≤ 2 * ‖β‖ := by
    calc
      (2 : ℝ) = ‖(2 : ℂ)‖ := by norm_num
      _ = ‖β + starRingEnd ℂ β * z‖ := by rw [hfst]
      _ ≤ ‖β‖ + ‖starRingEnd ℂ β‖ * ‖z‖ := (norm_add_le _ _).trans_eq (by rw [norm_mul])
      _ ≤ ‖β‖ + ‖β‖ := by
          rw [Complex.norm_conj]
          exact add_le_add_right (mul_le_of_le_one_right (norm_nonneg β) hz) ‖β‖
      _ = 2 * ‖β‖ := by ring
  linarith

end FlatGeodesic

/-! ### Section 5: The family `geodesicFt` ($f_t$) joining `(0, 0)` to `(2, 1)` -/

section GeodesicFt

/-- The family of complex geodesics
$f_t(z) = \left(2z \frac{1-t}{1-tz},\; z \frac{z - t}{1 - tz}\right)$
for $t \in (0, 1)$, joining $(0, 0)$ to $(2, 1)$. -/
noncomputable def geodesicFt (t : ℝ) (z : ℂ) : ℂ × ℂ :=
  (2 * z * (1 - (t : ℂ)) / (1 - (t : ℂ) * z), z * (z - (t : ℂ)) / (1 - (t : ℂ) * z))

/-- Defining formula for `geodesicFt`. -/
theorem geodesicFt_def (t : ℝ) (z : ℂ) :
    geodesicFt t z =
      (2 * z * (1 - (t : ℂ)) / (1 - (t : ℂ) * z), z * (z - (t : ℂ)) / (1 - (t : ℂ) * z)) := rfl

/-- Evaluation of `geodesicFt`. -/
@[simp]
theorem geodesicFt_apply (t : ℝ) (z : ℂ) :
    geodesicFt t z =
      (2 * z * (1 - (t : ℂ)) / (1 - (t : ℂ) * z), z * (z - (t : ℂ)) / (1 - (t : ℂ) * z)) := rfl

/-- `geodesicFt t 0 = (0, 0)`. -/
theorem geodesicFt_zero (t : ℝ) : geodesicFt t 0 = (0, 0) := by simp [geodesicFt_apply]

/-- For `t ∈ Ioo 0 1`, `geodesicFt t 1 = (2, 1)`. -/
theorem geodesicFt_one {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : geodesicFt t 1 = (2, 1) := by
  have h1t : (1 : ℂ) - (t : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr ht.2).ne'
  simp [geodesicFt_apply, h1t]

/-- For `t ∈ Ioo 0 1`, `geodesicFt t` maps `Metric.ball (0 : ℂ) 1` into
`Complex.symmetrizedBidisc`. -/
theorem geodesicFt_mapsTo {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Set.MapsTo (geodesicFt t) (Metric.ball (0 : ℂ) 1) Complex.symmetrizedBidisc := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hd_ne : 1 - (t : ℂ) * z ≠ 0 := fun h0 ↦ by
    have hnorm : ‖(t : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2.le).trans_lt hz
    have hnorm1 := congrArg norm (sub_eq_zero.mp h0)
    rw [norm_one] at hnorm1; linarith
  have hd_pos : 0 < ‖1 - (t : ℂ) * z‖ := norm_pos_iff.mpr hd_ne
  have h1z : 0 < 1 - ‖z‖ ^ 2 := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hz two_ne_zero)
  let s : ℂ := 2 * z * (1 - (t : ℂ)) / (1 - (t : ℂ) * z)
  let p : ℂ := z * (z - (t : ℂ)) / (1 - (t : ℂ) * z)
  have hid_num : (1 - (t : ℂ) * z) * starRingEnd ℂ (1 - (t : ℂ) * z) *
      (s - starRingEnd ℂ s * p) =
      2 * (1 - (t : ℂ)) * z * ((1 : ℂ) - ((‖z‖ ^ 2 : ℝ) : ℂ)) := by
    have hconj : starRingEnd ℂ (1 - (t : ℂ) * z) = 1 - (t : ℂ) * starRingEnd ℂ z := by simp
    have hs_conj : starRingEnd ℂ s =
        2 * starRingEnd ℂ z * (1 - (t : ℂ)) / starRingEnd ℂ (1 - (t : ℂ) * z) := by
      simp [s, map_ofNat]
    have hmul : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      simpa using Complex.conj_mul' z
    have hden_c : starRingEnd ℂ (1 - (t : ℂ) * z) ≠ 0 :=
      fun h0 ↦ hd_ne (by simpa using congrArg (starRingEnd ℂ) h0)
    dsimp only [s, p] at hs_conj ⊢
    rw [hs_conj]
    field_simp [hd_ne, hden_c]
    rw [hconj, ← hmul]
    ring
  have hid_norm_num : ‖1 - (t : ℂ) * z‖ ^ 2 * ‖s - starRingEnd ℂ s * p‖ =
      2 * (1 - t) * ‖z‖ * (1 - ‖z‖ ^ 2) := by
    have h1 : ‖(1 - (t : ℂ) * z) * starRingEnd ℂ (1 - (t : ℂ) * z)‖ =
        ‖1 - (t : ℂ) * z‖ ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _)]
    have := congrArg norm hid_num
    rw [norm_mul, h1, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr ht.2).le,
      show (1 : ℂ) - ((‖z‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg h1z.le] at this
    exact this
  have hid_den : ‖1 - (t : ℂ) * z‖ ^ 2 * (1 - ‖p‖ ^ 2) =
      (1 - ‖z‖ ^ 2) * (1 + ‖z‖ ^ 2 - 2 * t * z.re) := by
    have hnorm_p : ‖1 - (t : ℂ) * z‖ ^ 2 * ‖p‖ ^ 2 = ‖z * (z - (t : ℂ))‖ ^ 2 := by
      dsimp only [p]; rw [norm_div, div_pow]; field_simp [hd_pos.ne']
    rw [mul_sub, mul_one, hnorm_p]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
      Complex.one_im]
    ring
  have hstrict : 2 * (1 - t) * ‖z‖ * (1 - ‖z‖ ^ 2) <
      (1 - ‖z‖ ^ 2) * (1 + ‖z‖ ^ 2 - 2 * t * z.re) := by
    have hgap : 0 < (1 - ‖z‖) ^ 2 + 2 * t * (‖z‖ - z.re) :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr hz))
        (mul_nonneg (by linarith [ht.1]) (sub_nonneg.mpr (Complex.re_le_norm z)))
    exact (mul_lt_mul_of_pos_right (by linarith : 2 * (1 - t) * ‖z‖ <
      1 + ‖z‖ ^ 2 - 2 * t * z.re) h1z).trans_eq (mul_comm _ _)
  rw [geodesicFt_apply, Complex.mem_symmetrizedBidisc_iff]
  change ‖s - starRingEnd ℂ s * p‖ < 1 - ‖p‖ ^ 2
  rw [← mul_lt_mul_iff_right₀ (pow_pos hd_pos 2)]
  calc
    ‖1 - (t : ℂ) * z‖ ^ 2 * ‖s - starRingEnd ℂ s * p‖
      = 2 * (1 - t) * ‖z‖ * (1 - ‖z‖ ^ 2) := hid_norm_num
    _ < (1 - ‖z‖ ^ 2) * (1 + ‖z‖ ^ 2 - 2 * t * z.re) := hstrict
    _ = ‖1 - (t : ℂ) * z‖ ^ 2 * (1 - ‖p‖ ^ 2) := hid_den.symm

/-- Identity `-psi 1 (geodesicFt t z) = z` for any `z ≠ 1` with `1 - t * z ≠ 0`. -/
theorem neg_psi_one_geodesicFt_of_ne {t : ℝ} {z : ℂ} (hz1 : z ≠ 1)
    (hd : 1 - (t : ℂ) * z ≠ 0) : -psi 1 (geodesicFt t z) = z := by
  have hden : 2 - 2 * z * (1 - (t : ℂ)) / (1 - (t : ℂ) * z) ≠ 0 := by
    have hrewrite : 2 - 2 * z * (1 - (t : ℂ)) / (1 - (t : ℂ) * z) =
        2 * (1 - z) / (1 - (t : ℂ) * z) := by
      rw [eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd]
      ring
    rw [hrewrite]
    exact div_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hz1.symm)) hd
  simp only [psi_apply, geodesicFt_apply, map_one, one_mul]
  rw [neg_eq_iff_eq_neg, div_eq_iff hden]
  calc
    2 * (z * (z - (t : ℂ)) / (1 - (t : ℂ) * z)) - 2 * z * (1 - (t : ℂ)) / (1 - (t : ℂ) * z)
      = (2 * z * (z - (t : ℂ)) - 2 * z * (1 - (t : ℂ))) / (1 - (t : ℂ) * z) := by ring
    _ = (-z * (2 * (1 - (t : ℂ) * z) - 2 * z * (1 - (t : ℂ)))) / (1 - (t : ℂ) * z) := by
        congr 1; ring
    _ = -z * ((2 * (1 - (t : ℂ) * z) - 2 * z * (1 - (t : ℂ))) / (1 - (t : ℂ) * z)) := by ring
    _ = -z * (2 - 2 * z * (1 - (t : ℂ)) / (1 - (t : ℂ) * z)) := by
        rw [sub_div, mul_div_cancel_right₀ _ hd]

/-- For `t ∈ Ioo 0 1` and `z ∈ Metric.ball (0 : ℂ) 1`, `-psi 1 (geodesicFt t z) = z`. -/
theorem neg_psi_one_geodesicFt {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : -psi 1 (geodesicFt t z) = z := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hz1 : z ≠ 1 := fun h ↦ by rw [h, norm_one] at hz; exact lt_irrefl 1 hz
  have hd : 1 - (t : ℂ) * z ≠ 0 := fun h0 ↦ by
    have hnorm : ‖(t : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2.le).trans_lt hz
    have := congrArg norm (sub_eq_zero.mp h0)
    rw [norm_one] at this; linarith
  exact neg_psi_one_geodesicFt_of_ne hz1 hd

/-- Boundary derivative of `geodesicFt t` at `z = 1`:
`(geodesicFt t)'(1) = (2 / (1 - t)) • (1, 1)`. -/
theorem geodesicFt_deriv_one {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (geodesicFt t) (((2 / (1 - t) : ℝ) : ℂ) • ((1 : ℂ), (1 : ℂ))) 1 := by
  have h1t : (1 : ℂ) - (t : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr ht.2).ne'
  have hd : HasDerivAt (fun z : ℂ ↦ 1 - (t : ℂ) * z) (-(t : ℂ)) 1 := by
    simpa using (hasDerivAt_const 1 (1 : ℂ)).fun_sub ((hasDerivAt_id 1).const_mul (t : ℂ))
  have hnum1 : HasDerivAt (fun z : ℂ ↦ 2 * z * (1 - (t : ℂ))) (2 * (1 - (t : ℂ))) 1 := by
    simpa using ((hasDerivAt_id 1).const_mul (2 : ℂ)).mul_const (1 - (t : ℂ))
  have hq1 : HasDerivAt (fun z : ℂ ↦ 2 * z * (1 - (t : ℂ)) / (1 - (t : ℂ) * z))
      ((2 / (1 - t) : ℝ) : ℂ) 1 := by
    convert hnum1.fun_div hd (by simpa using h1t) using 1
    push_cast; simp only [mul_one]; field_simp [h1t]; ring
  have hnum2 : HasDerivAt (fun z : ℂ ↦ z * (z - (t : ℂ))) (2 - (t : ℂ)) 1 := by
    convert (hasDerivAt_id 1).fun_mul ((hasDerivAt_id 1).sub_const (t : ℂ)) using 1
    · ext; simp only [id_eq]
    · simp only [id_eq]; ring
  have hq2 : HasDerivAt (fun z : ℂ ↦ z * (z - (t : ℂ)) / (1 - (t : ℂ) * z))
      ((2 / (1 - t) : ℝ) : ℂ) 1 := by
    convert hnum2.fun_div hd (by simpa using h1t) using 1
    push_cast; simp only [mul_one]; field_simp [h1t]; ring
  change HasDerivAt (fun z : ℂ ↦ geodesicFt t z) _ 1
  simp only [geodesicFt_apply]
  convert hq1.prodMk hq2 using 1
  simp [Prod.smul_mk, smul_eq_mul]

/-- `geodesicFt t` is Lipschitz at `1` relative to `Metric.ball (0 : ℂ) 1` with boundary value
`(2, 1)`. -/
theorem geodesicFt_lipschitzAtBoundary {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    IsLipschitzAtBoundaryPt (Metric.ball (0 : ℂ) 1) 1 (geodesicFt t) (2, 1) := by
  have hdiff : DifferentiableOn ℂ (geodesicFt t) {z : ℂ | 1 - (t : ℂ) * z ≠ 0} := by
    intro z hz
    have h1 : DifferentiableWithinAt ℂ (fun w : ℂ ↦ 2 * w * (1 - (t : ℂ)))
        {z : ℂ | 1 - (t : ℂ) * z ≠ 0} z := by fun_prop
    have h2 : DifferentiableWithinAt ℂ (fun w : ℂ ↦ w * (w - (t : ℂ)))
        {z : ℂ | 1 - (t : ℂ) * z ≠ 0} z := by fun_prop
    have hd : DifferentiableWithinAt ℂ (fun w : ℂ ↦ 1 - (t : ℂ) * w)
        {z : ℂ | 1 - (t : ℂ) * z ≠ 0} z := by fun_prop
    exact (h1.div hd hz).prodMk (h2.div hd hz)
  have hopen : IsOpen {z : ℂ | 1 - (t : ℂ) * z ≠ 0} := isOpen_ne.preimage (by fun_prop)
  have h1t : (1 : ℂ) - (t : ℂ) * 1 ≠ 0 := by
    rw [mul_one]; exact_mod_cast (sub_pos.mpr ht.2).ne'
  rw [← geodesicFt_one ht]
  exact .of_differentiableOn_nhds (Metric.ball (0 : ℂ) 1) hdiff (hopen.mem_nhds h1t)

/-- Derivative of `psi ω ∘ geodesicFt t` at `0` equals `-(t + ω * (1 - t))`. -/
theorem psi_geodesicFt_deriv_zero (t : ℝ) (ω : ℂ) :
    deriv (psi ω ∘ geodesicFt t) 0 = -((t : ℂ) + ω * (1 - (t : ℂ))) := by
  have hd : HasDerivAt (fun z : ℂ ↦ 1 - (t : ℂ) * z) (-(t : ℂ)) 0 := by
    simpa using (hasDerivAt_const 0 (1 : ℂ)).fun_sub ((hasDerivAt_id 0).const_mul (t : ℂ))
  have hf1 : HasDerivAt (fun z : ℂ ↦ (geodesicFt t z).1) (2 * (1 - (t : ℂ))) 0 := by
    simpa [geodesicFt_apply] using
      (((hasDerivAt_id 0).const_mul (2 : ℂ)).mul_const (1 - (t : ℂ))).fun_div hd (by simp)
  have hf2 : HasDerivAt (fun z : ℂ ↦ (geodesicFt t z).2) (-(t : ℂ)) 0 := by
    simpa [geodesicFt_apply] using
      ((hasDerivAt_id 0).fun_mul ((hasDerivAt_id 0).sub_const (t : ℂ))).fun_div hd (by simp)
  have hnum : HasDerivAt (fun z : ℂ ↦ 2 * (geodesicFt t z).2 - ω * (geodesicFt t z).1)
      (2 * (-(t : ℂ)) - ω * (2 * (1 - (t : ℂ)))) 0 :=
    (hf2.const_mul 2).fun_sub (hf1.const_mul ω)
  have hden : HasDerivAt (fun z : ℂ ↦ 2 - starRingEnd ℂ ω * (geodesicFt t z).1)
      (-(starRingEnd ℂ ω * (2 * (1 - (t : ℂ))))) 0 := by
    simpa using (hasDerivAt_const 0 (2 : ℂ)).fun_sub (hf1.const_mul (starRingEnd ℂ ω))
  have hq : HasDerivAt (psi ω ∘ geodesicFt t) (-((t : ℂ) + ω * (1 - (t : ℂ)))) 0 := by
    change HasDerivAt (fun z : ℂ ↦ psi ω (geodesicFt t z)) _ 0
    simp only [psi_apply]
    convert hnum.fun_div hden (by simp [geodesicFt_apply]) using 1
    simp only [geodesicFt_zero, mul_zero, sub_zero]
    ring
  exact hq.deriv

/-- Uniqueness of `psi 1` among `{psi ω | ‖ω‖ ≤ 1}` as a left inverse to `geodesicFt t`
(`t ∈ Ioo 0 1`): `‖deriv (psi ω ∘ geodesicFt t) 0‖ = 1 ↔ ω = 1`. -/
theorem psi_geodesicFt_deriv_zero_iff {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) {ω : ℂ}
    (hω : ‖ω‖ ≤ 1) :
    ‖deriv (psi ω ∘ geodesicFt t) 0‖ = 1 ↔ ω = 1 := by
  rw [psi_geodesicFt_deriv_zero t ω, norm_neg]
  constructor
  · intro h1
    have hsq : ‖(t : ℂ) + ω * (1 - (t : ℂ))‖ ^ 2 = 1 := by rw [h1, one_pow]
    have hid : 1 - ‖(t : ℂ) + ω * (1 - (t : ℂ))‖ ^ 2 =
        2 * t * (1 - t) * (1 - ω.re) + (1 - t) ^ 2 * (1 - ‖ω‖ ^ 2) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
      ring
    rw [hsq, sub_self] at hid
    have h_pos1 : 0 < 2 * t * (1 - t) := mul_pos (mul_pos two_pos ht.1) (sub_pos.mpr ht.2)
    have h_nn1 : 0 ≤ 1 - ω.re := sub_nonneg.mpr ((Complex.re_le_norm ω).trans hω)
    have h_nn2 : 0 ≤ (1 - t) ^ 2 * (1 - ‖ω‖ ^ 2) :=
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hω))
    have hmul0 : 2 * t * (1 - t) * (1 - ω.re) = 0 := by nlinarith
    have hre1 : ω.re = 1 :=
      (sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left h_pos1.ne')).symm
    have him0 : ω.im = 0 := by
      have hns : ω.re ^ 2 + ω.im ^ 2 ≤ 1 := by
        simp only [sq]
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
        exact pow_le_one₀ (norm_nonneg _) hω
      rw [hre1, one_pow] at hns
      nlinarith [sq_nonneg ω.im]
    exact Complex.ext hre1 him0
  · rintro rfl; simp

end GeodesicFt

end

end Papers.arxiv_2409_10700
