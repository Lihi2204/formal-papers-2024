module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Lis, "Zeros of Planar Ising Models
   via Flat SU(2) Connections", arXiv:2409.19639, https://arxiv.org/abs/2409.19639, DOI:
   https://doi.org/10.1007/s00220-025-05516-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19639.AlignedFaceIsometry

import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Existence of Subdivided Planar Decompositions

Proves the existence of a `k = 3` subdivided planar decomposition for any oriented immersion
`(x, n)` of a consistently oriented simple-dual planar triangulation `Φ` (`arXiv:2409.19639`,
*Zeros of Planar Ising Models via Flat SU(2) Connections* by Marcin Lis) under standard Lean
axioms, via piecewise-linear `k = 3` bridge routing (`zBridge`) and
`IsStraightLinePlanarEmbedding` on `dualSubGraph Φ 3`, exporting
`exists_subdividedPlanarDecomposition_k3` and `exists_subdividedPlanarDecomposition`.

## Source correspondence

* `3d.tex`, lines 307–325: existence of a planar decomposition of
  any oriented immersion of a planar triangulation `G`.
-/

universe u w
namespace Papers.arxiv_2409_19639
open Matrix Real SimpleGraph
/-! ### 2. `k = 3` bridge routing and geometric separation lemmas -/
/-- Bundled layout and radius setup for the `k = 3` subdivided planar decomposition. -/
private structure RoutingSetup {V : Type u} {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})
    (htri : Φ.IsTriangulation) (ho : Φ.IsConsistentOrientation) (hχ : Φ.eulerChar = 2)
    (hsd : Φ.IsSimpleDual) (x : V → Fin 3 → ℝ) (n : Φ.Face → Fin 3 → ℝ) where
  hori : IsOrientedImmersion Φ htri ho x n
  L : TreeBoxLayout Φ htri ho hχ hsd
  cw_neg : L.cwSign = -1
  R_tri : ℝ
  R_tri_pos : 0 < R_tri
  radius_eq : L.radius = R_tri + 2
  hR_tri : ∀ c, cornerDist3D Φ htri x c < R_tri
namespace RoutingSetup
section Routing
variable {V : Type u} {G : SimpleGraph V} {Φ : G.SurfaceEmbedding.{u, w}}
  {htri : Φ.IsTriangulation} {ho : Φ.IsConsistentOrientation} {hχ : Φ.eulerChar = 2}
  {hsd : Φ.IsSimpleDual} {x : V → Fin 3 → ℝ} {n : Φ.Face → Fin 3 → ℝ}
  (S : RoutingSetup Φ htri ho hχ hsd x n)

private def R_ring : ℝ := S.R_tri + 1
private lemma R_tri_lt_R_ring : S.R_tri < S.R_ring := by rw [R_ring]; linarith
private lemma R_ring_pos : 0 < S.R_ring := by rw [R_ring]; linarith [S.R_tri_pos]
private lemma R_ring_lt_radius : S.R_ring < S.L.radius := by rw [R_ring, S.radius_eq]; linarith
private lemma R_tri_lt_radius : S.R_tri < S.L.radius := S.R_tri_lt_R_ring.trans S.R_ring_lt_radius
private lemma stepY_eq : S.L.stepY = 10 * (S.L.radius + 2) :=
  (TreeBoxLayout.stepY_def _).trans (by rw [TreeBoxLayout.unitStep_def])
private lemma stepX_eq : S.L.stepX = 10 * (S.L.radius + 2) :=
  (TreeBoxLayout.stepX_def _).trans (by rw [TreeBoxLayout.unitStep_def])
private noncomputable def iso : FaceIsometryData Φ htri ho x n :=
  alignedFaceIsometry S.hori S.L S.R_tri_lt_radius S.hR_tri
private lemma zFace_eq (u : Φ.Face) : S.iso.zFace u = ⟨S.L.xCenter u, S.L.yCenter u⟩ :=
  alignedFaceIsometry_zFace S.hori S.L S.R_tri_lt_radius S.hR_tri u
private noncomputable def dir (e : Φ.dualGraph.Dart) : ℂ := outDir S.iso hsd e
private lemma norm_dir (e : Φ.dualGraph.Dart) : ‖S.dir e‖ = 1 := norm_outDir S.iso e
private lemma dir_re_abs_le (e : Φ.dualGraph.Dart) : |(S.dir e).re| ≤ 1 :=
  (Complex.abs_re_le_norm (S.dir e)).trans (S.norm_dir e).le
private lemma dir_im_abs_le (e : Φ.dualGraph.Dart) : |(S.dir e).im| ≤ 1 :=
  (Complex.abs_im_le_norm (S.dir e)).trans (S.norm_dir e).le
private lemma dir_signs (u : Φ.Face) :
    S.dir (S.L.distDart u) = (faceSign S.L u : ℂ) * Complex.I ∧
      0 < (S.dir (S.L.rightDart u)).re ∧ (S.dir (S.L.leftDart u)).re < 0 :=
  aligned_outDir_signs S.hori S.L S.R_tri_lt_radius S.hR_tri u
private lemma dir_im_abs_lt_one_side {u : Φ.Face} {e : Φ.dualGraph.Dart}
    (he : e = S.L.rightDart u ∨ e = S.L.leftDart u) : |(S.dir e).im| < 1 := by
  have hn := congrArg (· ^ 2) (S.norm_dir e); rw [Complex.sq_norm, Complex.normSq_apply] at hn
  have hre_ne : (S.dir e).re ≠ 0 :=
    he.elim (fun h ↦ h ▸ (S.dir_signs u).2.1.ne') (fun h ↦ h ▸ (S.dir_signs u).2.2.ne)
  exact abs_lt.mpr
    ⟨by nlinarith [sq_pos_of_ne_zero hre_ne], by nlinarith [sq_pos_of_ne_zero hre_ne]⟩
private lemma zPort_spoke (e : Φ.dualGraph.Dart) :
    ∃ h_e : ℝ, 0 < h_e ∧ h_e < S.R_tri ∧
      S.iso.zPort hsd e = S.iso.zFace e.fst + (h_e : ℂ) * S.dir e :=
  aligned_zPort_spoke S.hori S.L S.R_tri_lt_radius S.hR_tri e
private lemma xCoord_sub_of_add_le {a b k : ℕ} (h : a + k ≤ b) :
    S.L.cwSign * S.L.stepX * (b : ℝ) + (k : ℝ) * S.L.stepX ≤
      S.L.cwSign * S.L.stepX * (a : ℝ) := by
  rw [S.cw_neg]; have hab : (a : ℝ) + (k : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
  nlinarith [S.L.stepX_pos]
private lemma xCoord_sub_of_lt {a b : ℕ} (h : a < b) :
    S.L.cwSign * S.L.stepX * (b : ℝ) + S.L.stepX ≤ S.L.cwSign * S.L.stepX * (a : ℝ) := by
  simpa using S.xCoord_sub_of_add_le (k := 1) (by omega)
private lemma xCenter_add_stepX_le_right (u : Φ.Face) :
    S.L.xCenter u + S.L.stepX ≤ S.L.xTarget (S.L.rightDart u) := by
  rw [TreeBoxLayout.xCenter_def, TreeBoxLayout.xTarget_def]
  exact S.xCoord_sub_of_lt (S.L.targetIdx_right_lt_xCenterIdx u)
private lemma xTarget_left_add_stepX_le_center (u : Φ.Face) :
    S.L.xTarget (S.L.leftDart u) + S.L.stepX ≤ S.L.xCenter u := by
  rw [TreeBoxLayout.xCenter_def, TreeBoxLayout.xTarget_def]
  exact S.xCoord_sub_of_lt (S.L.xCenterIdx_lt_targetIdx_left u)
private lemma xCoord_ne_sep {a b : ℕ} (hne : a ≠ b) :
    S.L.stepX ≤ |S.L.cwSign * S.L.stepX * (a : ℝ) - S.L.cwSign * S.L.stepX * (b : ℝ)| := by
  rcases lt_or_gt_of_ne hne with h | h
  · have := S.xCoord_sub_of_lt h; rw [abs_of_pos (by linarith [S.L.stepX_pos])]; linarith
  · have := S.xCoord_sub_of_lt h; rw [abs_of_neg (by linarith [S.L.stepX_pos])]; linarith
private lemma same_depth_x_sep {u v : Φ.Face} (hne : u ≠ v) (hdep : S.L.depth u = S.L.depth v) :
    S.L.xTarget (S.L.rightDart v) + 3 * S.L.stepX ≤ S.L.xTarget (S.L.leftDart u) ∨
      S.L.xTarget (S.L.rightDart u) + 3 * S.L.stepX ≤ S.L.xTarget (S.L.leftDart v) :=
  (S.L.same_depth_strip_sep hne hdep).imp
    (fun h ↦ by simpa [TreeBoxLayout.xTarget_def] using S.xCoord_sub_of_add_le h)
    (fun h ↦ by simpa [TreeBoxLayout.xTarget_def] using S.xCoord_sub_of_add_le h)
private lemma yCenter_sep_of_depth_lt {u v : Φ.Face} (h : S.L.depth u < S.L.depth v) :
    S.L.yCenter v + S.L.stepY ≤ S.L.yCenter u := by
  rw [TreeBoxLayout.yCenter_def, TreeBoxLayout.yCenter_def]
  have : ((S.L.depth u + 1 : ℕ) : ℝ) + 1 ≤ ((S.L.depth v + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : S.L.depth u + 1 + 1 ≤ S.L.depth v + 1)
  nlinarith [S.L.stepY_pos]
private lemma diff_depth_y_sep {u v : Φ.Face} (hdep : S.L.depth u ≠ S.L.depth v) :
    S.L.stepY ≤ |S.L.yCenter u - S.L.yCenter v| := by
  rcases lt_or_gt_of_ne hdep with h | h
  · have := S.yCenter_sep_of_depth_lt h; rw [abs_of_pos (by linarith [S.L.stepY_pos])]; linarith
  · have := S.yCenter_sep_of_depth_lt h; rw [abs_of_neg (by linarith [S.L.stepY_pos])]; linarith
/-- The `k = 3` bridge subdivision coordinates `zBridge : Φ.dualGraph.Dart → Fin 4 → ℂ`. -/
private noncomputable def zBridge (e : Φ.dualGraph.Dart) : Fin 4 → ℂ
  | 0 => S.iso.zPort hsd e
  | 1 => S.iso.zFace e.fst + (S.R_ring : ℂ) * S.dir e
  | 2 => @ite ℂ (e = S.L.distDart e.fst) (Classical.propDecidable _)
      ⟨S.L.xCenter e.fst, S.L.yCenter e.fst + faceSign S.L e.fst * S.L.radius⟩
      ⟨S.L.xTarget e, (S.iso.zFace e.fst + (S.R_ring : ℂ) * S.dir e).im⟩
  | 3 => @ite ℂ (S.L.isTreeDart e) (Classical.propDecidable _)
      (@ite ℂ (S.L.isChildDart e) (Classical.propDecidable _)
        ⟨S.L.xCenter e.snd, S.L.yCenter e.snd + 3 * S.L.radius⟩
        ⟨S.L.xCenter e.fst, S.L.yCenter e.fst + 2 * S.L.radius⟩)
      ⟨S.L.xSlot e, S.L.archY e⟩
/-- Induced vertex position map on `dualSubGraph Φ 3`. -/
private noncomputable def pos : Φ.Face ⊕ (Φ.dualGraph.Dart × Fin 4) → ℂ
  | Sum.inl u => S.iso.zFace u
  | Sum.inr (e, i) => S.zBridge e i
private lemma zBridge_one_eq (e : Φ.dualGraph.Dart) :
    S.zBridge e 1 = ⟨S.L.xCenter e.fst + S.R_ring * (S.dir e).re,
      S.L.yCenter e.fst + S.R_ring * (S.dir e).im⟩ := by
  simp [zBridge, S.zFace_eq, Complex.ext_iff]
private lemma zBridge_two_dist (u : Φ.Face) :
    S.zBridge (S.L.distDart u) 2 =
      ⟨S.L.xCenter u, S.L.yCenter u + faceSign S.L u * S.L.radius⟩ := by
  simp only [zBridge, S.L.distDart_fst u]; split_ifs <;> rfl
private lemma zBridge_two_side {e : Φ.dualGraph.Dart} (hne : e ≠ S.L.distDart e.fst) :
    S.zBridge e 2 = ⟨S.L.xTarget e, (S.zBridge e 1).im⟩ := by
  simp only [zBridge, ite_eq_right_iff]; exact fun h ↦ absurd h hne
private lemma zBridge_three_child {e : Φ.dualGraph.Dart} (hch : S.L.isChildDart e) :
    S.zBridge e 3 = ⟨S.L.xCenter e.snd, S.L.yCenter e.snd + 3 * S.L.radius⟩ := by
  have htr := ((S.L.isChildDart_iff e).mp hch).1
  classical simp only [zBridge, ite_eq_left_iff.mpr (fun h ↦ absurd htr h),
    ite_eq_left_iff.mpr (fun h ↦ absurd hch h)]
private lemma zBridge_three_parent {e : Φ.dualGraph.Dart} (hp : S.L.isParentDart e) :
    S.zBridge e 3 = ⟨S.L.xCenter e.fst, S.L.yCenter e.fst + 2 * S.L.radius⟩ := by
  have hp' := (S.L.isParentDart_iff e).mp hp
  have hnc : ¬ S.L.isChildDart e := fun hc ↦ by have := (S.L.isChildDart_iff e).mp hc; omega
  classical simp only [zBridge, ite_eq_left_iff.mpr (fun h ↦ absurd hp'.1 h),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hnc)]
private lemma zBridge_three_port {e : Φ.dualGraph.Dart} (hnt : ¬ S.L.isTreeDart e) :
    S.zBridge e 3 = ⟨S.L.xSlot e, S.L.archY e⟩ := by
  classical simp only [zBridge, ite_eq_right_iff.mpr (fun h ↦ absurd h hnt)]
private lemma side_ne_dist {u : Φ.Face} {e : Φ.dualGraph.Dart}
    (he : e = S.L.rightDart u ∨ e = S.L.leftDart u) : e ≠ S.L.distDart e.fst := fun h ↦ by
  rcases he with rfl | rfl
  · rw [S.L.rightDart_fst] at h; have := (S.dir_signs u).2.1; rw [h, (S.dir_signs u).1] at this
    simp at this
  · rw [S.L.leftDart_fst] at h; have := (S.dir_signs u).2.2; rw [h, (S.dir_signs u).1] at this
    simp at this
private lemma zBridge_one_im_bounds {u : Φ.Face} {e : Φ.dualGraph.Dart}
    (he : e = S.L.rightDart u ∨ e = S.L.leftDart u) :
    |(S.zBridge e 1).im - S.L.yCenter u| < S.R_ring := by
  have hfst : e.fst = u := by rcases he with rfl | rfl <;> simp
  rw [S.zBridge_one_eq, hfst]; simp only [add_sub_cancel_left, abs_mul, abs_of_pos S.R_ring_pos]
  nlinarith [S.dir_im_abs_lt_one_side he, S.R_ring_pos]
private lemma yCenter_child_eq {e : Φ.dualGraph.Dart} (hch : S.L.isChildDart e) :
    S.L.yCenter e.snd = S.L.yCenter e.fst - S.L.stepY := by
  rw [TreeBoxLayout.yCenter_def, TreeBoxLayout.yCenter_def, ((S.L.isChildDart_iff e).mp hch).2]
  push_cast; ring
private lemma child_snd_ne_root {e : Φ.dualGraph.Dart} (hch : S.L.isChildDart e) :
    e.snd ≠ S.L.root := fun h ↦ by
  have hd := ((S.L.isChildDart_iff e).mp hch).2; rw [h, TreeBoxLayout.depth_root] at hd; omega
private lemma xTarget_eq_xCenter_of_dist_root :
    S.L.xTarget (S.L.distDart S.L.root) = S.L.xCenter S.L.root := by
  rw [TreeBoxLayout.xTarget_def, S.L.targetIdx_distDart_root, TreeBoxLayout.xCenter_def]

/-! #### 2A. Radial & box-interior separation lemmas -/

private lemma norm_sub_zFace_of_openSegment_inner (e : Φ.dualGraph.Dart) {z : ℂ}
    (hz : z ∈ openSegment ℝ (S.zBridge e 0) (S.zBridge e 1)) :
    ∃ t : ℝ, 0 < t ∧ t < S.R_ring ∧ z = S.iso.zFace e.fst + (t : ℂ) * S.dir e ∧
      ‖S.zBridge e 0 - S.iso.zFace e.fst‖ < t := by
  obtain ⟨h_e, hh_pos, hh_lt, hzp⟩ := S.zPort_spoke e; rcases hz with ⟨s, t, hs, ht, hst, rfl⟩
  have hr_lt : h_e < S.R_ring := hh_lt.trans S.R_tri_lt_R_ring
  refine ⟨s * h_e + t * S.R_ring, by nlinarith, by nlinarith, ?_, ?_⟩
  · rw [show S.zBridge e 0 = S.iso.zPort hsd e from rfl, hzp,
      show S.zBridge e 1 = S.iso.zFace e.fst + (S.R_ring : ℂ) * S.dir e from rfl]
    simp only [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]
    have hstC : (s : ℂ) + (t : ℂ) = 1 := by exact_mod_cast hst
    linear_combination S.iso.zFace e.fst * hstC
  · have hn0 : ‖S.zBridge e 0 - S.iso.zFace e.fst‖ = h_e := by
      rw [show S.zBridge e 0 = S.iso.zPort hsd e from rfl, hzp, add_sub_cancel_left, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hh_pos.le, S.norm_dir e, mul_one]
    rw [hn0]; nlinarith
private lemma ray_mem_closedBox {u : Φ.Face} {e : Φ.dualGraph.Dart}
    {t : ℝ} (ht0 : 0 ≤ t) (htR : t ≤ S.L.radius) :
    S.iso.zFace u + (t : ℂ) * S.dir e ∈ S.L.closedBox u := by
  rw [TreeBoxLayout.mem_closedBox_iff, TreeBoxLayout.unitStep_def]
  have hre : |(S.iso.zFace u + (t : ℂ) * S.dir e).re - S.L.xCenter u| = t * |(S.dir e).re| := by
    rw [S.zFace_eq u]; simp [abs_mul, abs_of_nonneg ht0]
  have him : |(S.iso.zFace u + (t : ℂ) * S.dir e).im - S.L.yCenter u| = t * |(S.dir e).im| := by
    rw [S.zFace_eq u]; simp [abs_mul, abs_of_nonneg ht0]
  exact ⟨by linarith [hre, mul_le_mul_of_nonneg_left (S.dir_re_abs_le e) ht0],
    by linarith [him, mul_le_mul_of_nonneg_left (S.dir_im_abs_le e) ht0]⟩
private lemma ray_re_sign {u : Φ.Face} {e : Φ.dualGraph.Dart} {t : ℝ} (ht : 0 < t) :
    let z := S.iso.zFace u + (t : ℂ) * S.dir e
    (e = S.L.distDart u → z.re = S.L.xCenter u) ∧
    (e = S.L.rightDart u → S.L.xCenter u < z.re) ∧
    (e = S.L.leftDart u → z.re < S.L.xCenter u) := by
  intro z; have hre : z.re = S.L.xCenter u + t * (S.dir e).re := by simp [z, S.zFace_eq u]
  exact ⟨fun h ↦ by rw [hre, h, (S.dir_signs u).1]; simp,
    fun h ↦ by rw [hre, h]; nlinarith [(S.dir_signs u).2.1],
    fun h ↦ by rw [hre, h]; nlinarith [(S.dir_signs u).2.2]⟩
private lemma horiz_bounds {u : Φ.Face} {e : Φ.dualGraph.Dart}
    (he : e = S.L.rightDart u ∨ e = S.L.leftDart u) {z : ℂ}
    (hz : z ∈ openSegment ℝ (S.zBridge e 1) (S.zBridge e 2)) :
    z.im = (S.zBridge e 1).im ∧ S.R_ring < ‖z - S.iso.zFace u‖ ∧
      (e = S.L.rightDart u → S.L.xCenter u < (S.zBridge e 1).re ∧
        (S.zBridge e 1).re < z.re ∧ z.re < S.L.xTarget e) ∧
      (e = S.L.leftDart u → S.L.xTarget e < z.re ∧
        z.re < (S.zBridge e 1).re ∧ (S.zBridge e 1).re < S.L.xCenter u) := by
  have hfst : e.fst = u := by rcases he with rfl | rfl <;> simp
  have h2 := S.zBridge_two_side (S.side_ne_dist he)
  have him : z.im = (S.zBridge e 1).im := openSegment_im_eq (by rw [h2]) hz
  have hX := S.stepX_eq; have hR := S.L.radius_pos
  have hr : ((S.zBridge e 1).re - S.L.xCenter u) ^ 2 < (z.re - S.L.xCenter u) ^ 2 →
      S.R_ring < ‖z - S.iso.zFace u‖ := fun hsq ↦ by
    have hn : ‖S.zBridge e 1 - S.iso.zFace u‖ = S.R_ring := by
      rw [show S.zBridge e 1 = S.iso.zFace u + (S.R_ring : ℂ) * S.dir e by simp [zBridge, hfst],
        add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg S.R_ring_pos.le,
        S.norm_dir e, mul_one]
    have hsq1 := congrArg (· ^ 2) hn
    rw [Complex.sq_norm, Complex.normSq_apply, S.zFace_eq u] at hsq1
    have hsqz : ‖z - S.iso.zFace u‖ ^ 2 =
        (z.re - S.L.xCenter u) ^ 2 + ((S.zBridge e 1).im - S.L.yCenter u) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, S.zFace_eq u]
      simp only [Complex.sub_re, Complex.sub_im, him]; ring
    simp only [Complex.sub_re, Complex.sub_im] at hsq1
    nlinarith [norm_nonneg (z - S.iso.zFace u), S.R_ring_pos]
  rcases he with rfl | rfl
  · have hre1 : S.L.xCenter u < (S.zBridge (S.L.rightDart u) 1).re ∧
        (S.zBridge (S.L.rightDart u) 1).re ≤ S.L.xCenter u + S.R_ring := by
      rw [S.zBridge_one_eq, S.L.rightDart_fst]
      exact ⟨by nlinarith [(S.dir_signs u).2.1, S.R_ring_pos],
        by nlinarith [(abs_le.mp (S.dir_re_abs_le (S.L.rightDart u))).2, S.R_ring_pos]⟩
    have hlt12 : (S.zBridge (S.L.rightDart u) 1).re < (S.zBridge (S.L.rightDart u) 2).re := by
      rw [h2]; linarith [S.xCenter_add_stepX_le_right u, S.R_ring_lt_radius]
    have hioo := openSegment_re_mem_Ioo hlt12 hz; rw [h2] at hioo
    refine ⟨him, hr (by nlinarith), fun _ ↦ ⟨hre1.1, hioo.1, hioo.2⟩, fun h ↦ ?_⟩
    have h1 := (S.dir_signs u).2.1; rw [h] at h1; linarith [(S.dir_signs u).2.2]
  · have hre1 : (S.zBridge (S.L.leftDart u) 1).re < S.L.xCenter u ∧
        S.L.xCenter u - S.R_ring ≤ (S.zBridge (S.L.leftDart u) 1).re := by
      rw [S.zBridge_one_eq, S.L.leftDart_fst]
      exact ⟨by nlinarith [(S.dir_signs u).2.2, S.R_ring_pos],
        by nlinarith [(abs_le.mp (S.dir_re_abs_le (S.L.leftDart u))).1, S.R_ring_pos]⟩
    have hlt21 : (S.zBridge (S.L.leftDart u) 2).re < (S.zBridge (S.L.leftDart u) 1).re := by
      rw [h2]; linarith [S.xTarget_left_add_stepX_le_center u, S.R_ring_lt_radius]
    have hioo := openSegment_re_mem_Ioo hlt21 (by rwa [openSegment_symm] at hz); rw [h2] at hioo
    refine ⟨him, hr (by nlinarith), fun h ↦ ?_, fun _ ↦ ⟨hioo.1, hioo.2, hre1.1⟩⟩
    have h2 := (S.dir_signs u).2.2; rw [h] at h2; linarith [(S.dir_signs u).2.1]
private lemma horiz_x_in_face_span {u : Φ.Face} {e : Φ.dualGraph.Dart}
    (he : e = S.L.rightDart u ∨ e = S.L.leftDart u) {z : ℂ}
    (hz : z ∈ openSegment ℝ (S.zBridge e 1) (S.zBridge e 2)) :
    S.L.xTarget (S.L.leftDart u) < z.re ∧ z.re < S.L.xTarget (S.L.rightDart u) := by
  have hb := S.horiz_bounds he hz
  rcases he with rfl | rfl
  · exact ⟨by linarith [(hb.2.2.1 rfl).1, (hb.2.2.1 rfl).2.1,
      S.xTarget_left_add_stepX_le_center u, S.L.stepX_pos], (hb.2.2.1 rfl).2.2⟩
  · exact ⟨(hb.2.2.2 rfl).1, by linarith [(hb.2.2.2 rfl).2.1, (hb.2.2.2 rfl).2.2,
      S.xCenter_add_stepX_le_right u, S.L.stepX_pos]⟩
private lemma horiz_notMem_closedBox_of_ne {u v : Φ.Face} {e : Φ.dualGraph.Dart}
    (he : e = S.L.rightDart u ∨ e = S.L.leftDart u) (hne : u ≠ v) {z : ℂ}
    (hz : z ∈ openSegment ℝ (S.zBridge e 1) (S.zBridge e 2)) : z ∉ S.L.closedBox v := by
  intro hbox; rw [TreeBoxLayout.mem_closedBox_iff] at hbox
  by_cases hdep : S.L.depth u = S.L.depth v
  · have hspan := S.horiz_x_in_face_span he hz; have hbx := abs_le.mp hbox.1
    have hX := S.L.stepX_def; have hW := S.L.unitStep_pos
    rcases S.same_depth_x_sep hne hdep with hsep | hsep <;>
      linarith [S.xTarget_left_add_stepX_le_center v, S.xCenter_add_stepX_le_right v]
  · have hy := S.diff_depth_y_sep hdep; have hby := abs_le.mp hbox.2
    have huy := abs_lt.mp ((S.horiz_bounds he hz).1 ▸ S.zBridge_one_im_bounds he)
    have hY := S.stepY_eq; have hR := S.L.radius_pos; have hRr := S.R_ring_lt_radius
    rcases le_or_gt 0 (S.L.yCenter u - S.L.yCenter v) with h | h <;>
      [rw [abs_of_nonneg h] at hy; rw [abs_of_neg h] at hy] <;> linarith
private lemma horiz_disjoint {u v : Φ.Face} {e₁ e₂ : Φ.dualGraph.Dart}
    (he₁ : e₁ = S.L.rightDart u ∨ e₁ = S.L.leftDart u)
    (he₂ : e₂ = S.L.rightDart v ∨ e₂ = S.L.leftDart v) (hne : e₁ ≠ e₂) :
    Disjoint (openSegment ℝ (S.zBridge e₁ 1) (S.zBridge e₁ 2))
      (openSegment ℝ (S.zBridge e₂ 1) (S.zBridge e₂ 2)) := by
  refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
  by_cases huv : u = v
  · subst huv; have hb1 := S.horiz_bounds he₁ hz1; have hb2 := S.horiz_bounds he₂ hz2
    rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
    · exact hne rfl
    · linarith [(hb1.2.2.1 rfl).1, (hb1.2.2.1 rfl).2.1, (hb2.2.2.2 rfl).2.1, (hb2.2.2.2 rfl).2.2]
    · linarith [(hb1.2.2.2 rfl).2.1, (hb1.2.2.2 rfl).2.2, (hb2.2.2.1 rfl).1, (hb2.2.2.1 rfl).2.1]
    · exact hne rfl
  · by_cases hdep : S.L.depth u = S.L.depth v
    · have hs1 := S.horiz_x_in_face_span he₁ hz1; have hs2 := S.horiz_x_in_face_span he₂ hz2
      rcases S.same_depth_x_sep huv hdep with hsep | hsep <;> linarith [S.L.stepX_pos]
    · have hy := S.diff_depth_y_sep hdep; have hY := S.stepY_eq
      have h1 := abs_lt.mp ((S.horiz_bounds he₁ hz1).1 ▸ S.zBridge_one_im_bounds he₁)
      have h2 := abs_lt.mp ((S.horiz_bounds he₂ hz2).1 ▸ S.zBridge_one_im_bounds he₂)
      have hRr := S.R_ring_lt_radius; have hR := S.L.radius_pos
      rcases le_or_gt 0 (S.L.yCenter u - S.L.yCenter v) with h | h <;>
        [rw [abs_of_nonneg h] at hy; rw [abs_of_neg h] at hy] <;> linarith

/-! #### 2B. Vertical tree-drop, vertical port-drop, and port-arch separation lemmas -/

private lemma xCenter_ne_xSlot {c : Φ.Face} (hc : c ≠ S.L.root) (q : Φ.dualGraph.Dart) :
    S.L.xCenter c ≠ S.L.xSlot q := fun h ↦ by
  have hsep := S.xCoord_ne_sep (S.L.xCenterIdx_ne_two_mul_slot hc q)
  rw [← TreeBoxLayout.xCenter_def, ← TreeBoxLayout.xSlot_def, h, sub_self, abs_zero] at hsep
  linarith [S.L.stepX_pos]
private lemma xCenter_ne_of_ne_root {c₁ c₂ : Φ.Face} (hc₁ : c₁ ≠ S.L.root) (hc₂ : c₂ ≠ S.L.root)
    (hne : c₁ ≠ c₂) : S.L.xCenter c₁ ≠ S.L.xCenter c₂ := fun h ↦ by
  have hsep := S.xCoord_ne_sep (S.L.xCenterIdx_ne_of_ne_root hc₁ hc₂ hne)
  rw [← TreeBoxLayout.xCenter_def, ← TreeBoxLayout.xCenter_def, h, sub_self, abs_zero] at hsep
  linarith [S.L.stepX_pos]
private lemma xSlot_ne_of_ne {q₁ q₂ : Φ.dualGraph.Dart} (hne : q₁ ≠ q₂) :
    S.L.xSlot q₁ ≠ S.L.xSlot q₂ := fun h ↦ by
  have hsep := S.xCoord_ne_sep (a := 2 * (S.L.contourIdx q₁ : ℕ))
    (b := 2 * (S.L.contourIdx q₂ : ℕ))
    (fun heq ↦ hne (S.L.contourIdx.injective (Fin.ext (by omega))))
  rw [← TreeBoxLayout.xSlot_def, ← TreeBoxLayout.xSlot_def, h, sub_self, abs_zero] at hsep
  linarith [S.L.stepX_pos]
private lemma vTree_point_notMem_closedBox {e : Φ.dualGraph.Dart} (hch : S.L.isChildDart e)
    {y : ℝ} (hlo : S.L.yCenter e.snd + S.L.radius < y) (hhi : y < S.L.yCenter e.fst + S.R_ring)
    (hroot : e = S.L.distDart S.L.root → y < S.L.yCenter S.L.root - S.L.radius) (u : Φ.Face) :
    (⟨S.L.xCenter e.snd, y⟩ : ℂ) ∉ S.L.closedBox u := fun hbox ↦ by
  rw [TreeBoxLayout.mem_closedBox_iff] at hbox
  have hW := S.L.unitStep_pos; have hR := S.L.radius_pos
  have hX := S.L.stepX_def; have hY := S.stepY_eq
  have hch_tr : S.L.isTreeDart e := ((S.L.isChildDart_iff e).mp hch).1
  by_cases hu : u = e.snd
  · subst hu; linarith [(abs_le.mp hbox.2).2]
  · by_cases hur : u = S.L.root
    · subst hur
      by_cases hpr : e.fst = S.L.root
      · rcases S.L.dart_eq_dist_or_right_or_left e with hd | hr | hl
        · rw [hpr] at hd; linarith [(abs_le.mp hbox.2).1, hroot hd]
        · rw [hpr] at hr; have hxr := S.xCenter_add_stepX_le_right S.L.root
          rw [← hr, S.L.xTarget_of_isTree hch_tr] at hxr; linarith [(abs_le.mp hbox.1).2]
        · rw [hpr] at hl; have hxl := S.xTarget_left_add_stepX_le_center S.L.root
          rw [← hl, S.L.xTarget_of_isTree hch_tr] at hxl; linarith [(abs_le.mp hbox.1).1]
      · have hyp : S.L.yCenter e.fst + S.L.stepY ≤ S.L.yCenter S.L.root :=
          S.yCenter_sep_of_depth_lt
            (by rw [TreeBoxLayout.depth_root]; exact S.L.depth_pos_of_ne_root hpr)
        linarith [(abs_le.mp hbox.2).1, S.R_ring_lt_radius]
    · have hsep := S.xCoord_ne_sep
        (S.L.xCenterIdx_ne_of_ne_root (S.child_snd_ne_root hch) hur (Ne.symm hu))
      rw [← TreeBoxLayout.xCenter_def, ← TreeBoxLayout.xCenter_def] at hsep; linarith [hbox.1]
private lemma vPort_point_notMem_closedBox {q : Φ.dualGraph.Dart}
    {y : ℝ} (hroot : q = S.L.distDart S.L.root → y < S.L.yCenter S.L.root - S.L.radius)
    (u : Φ.Face) : (⟨S.L.xSlot q, y⟩ : ℂ) ∉ S.L.closedBox u := fun hbox ↦ by
  rw [TreeBoxLayout.mem_closedBox_iff] at hbox
  have hW := S.L.unitStep_pos; have hX := S.L.stepX_def
  have hcontra : S.L.xCenterIdx u ≠ 2 * (S.L.contourIdx q : ℕ) → False := fun hne ↦ by
    have hsep := S.xCoord_ne_sep hne
    rw [← TreeBoxLayout.xCenter_def, ← TreeBoxLayout.xSlot_def, abs_sub_comm] at hsep
    linarith [hbox.1]
  by_cases hur : u = S.L.root
  · subst hur
    by_cases hqr : q = S.L.distDart S.L.root
    · linarith [(abs_le.mp hbox.2).1, hroot hqr]
    · refine hcontra ?_
      by_cases htr : S.L.isTreeDart (S.L.distDart S.L.root)
      · rw [S.L.xCenterIdx_root_of_isTree htr]
        exact S.L.xCenterIdx_ne_two_mul_slot
          (S.child_snd_ne_root (S.L.isChildDart_distDart_root htr)) q
      · rw [S.L.xCenterIdx_root_of_not_isTree htr]
        exact fun h ↦ hqr (S.L.contourIdx.injective (Fin.ext (by omega))).symm
  · exact hcontra (S.L.xCenterIdx_ne_two_mul_slot hur q)
private lemma vTree_point_notMem_horiz {u : Φ.Face} {e d : Φ.dualGraph.Dart}
    (he : e = S.L.rightDart u ∨ e = S.L.leftDart u) (hd : S.L.isChildDart d)
    {y : ℝ} (hlo : S.L.yCenter d.snd + S.L.radius < y) (hhi : y < S.L.yCenter d.fst + S.R_ring) :
    (⟨S.L.xCenter d.snd, y⟩ : ℂ) ∉ openSegment ℝ (S.zBridge e 1) (S.zBridge e 2) := fun hmem ↦ by
  have hd' := (S.L.isChildDart_iff d).mp hd; have hb := S.horiz_bounds he hmem
  have hy_u : |y - S.L.yCenter u| < S.R_ring := by
    rw [show y = (S.zBridge e 1).im from hb.1]; exact S.zBridge_one_im_bounds he
  have hY := S.stepY_eq; have hR := S.L.radius_pos; have hRr := S.R_ring_lt_radius
  have hdy := S.yCenter_child_eq hd
  have hdu_le : S.L.depth u = S.L.depth d.fst ∨ S.L.depth u = S.L.depth d.snd := by
    by_contra hne; push Not at hne
    have h1 : S.L.depth u < S.L.depth d.fst ∨ S.L.depth d.snd < S.L.depth u := by
      have := hd'.2; omega
    rcases h1 with hlt | hgt
    · linarith [S.yCenter_sep_of_depth_lt hlt, (abs_lt.mp hy_u).1]
    · linarith [S.yCenter_sep_of_depth_lt hgt, (abs_lt.mp hy_u).2]
  rcases hdu_le with hdep | hdep
  · have hxc_cases : S.L.xCenter d.snd = S.L.xCenter d.fst ∨
        S.L.xCenter d.snd = S.L.xTarget (S.L.rightDart d.fst) ∨
        S.L.xCenter d.snd = S.L.xTarget (S.L.leftDart d.fst) := by
      rcases S.L.dart_eq_dist_or_right_or_left d with hdd | hdr | hdl
      · left; have hr : d.fst = S.L.root := by
          by_contra hnr; rw [S.L.distDart_of_ne_root hnr] at hdd
          have hp := (S.L.isParentDart_iff _).mp (S.L.isParentDart_parentDart hnr)
          rw [← hdd] at hp; have := hp.2; have := hd'.2; omega
        rw [hr, ← S.L.xTarget_of_isTree hd'.1, hdd, hr, S.xTarget_eq_xCenter_of_dist_root]
      · exact Or.inr (Or.inl (by rw [← hdr, S.L.xTarget_of_isTree hd'.1]))
      · exact Or.inr (Or.inr (by rw [← hdl, S.L.xTarget_of_isTree hd'.1]))
    have hloX := S.xTarget_left_add_stepX_le_center d.fst
    have hhiX := S.xCenter_add_stepX_le_right d.fst; have hXp := S.L.stepX_pos
    by_cases huv : u = d.fst
    · subst huv; rcases he with rfl | rfl
      · have h := hb.2.2.1 rfl; rcases hxc_cases with hxc | hxc | hxc <;> linarith
      · have h := hb.2.2.2 rfl; rcases hxc_cases with hxc | hxc | hxc <;> linarith
    · have hspan := S.horiz_x_in_face_span he hmem
      rcases hxc_cases with hxc | hxc | hxc <;>
        rcases S.same_depth_x_sep huv hdep with hsep | hsep <;> linarith
  · have hne_uc : u ≠ d.snd := fun h ↦ by subst h; linarith [(abs_lt.mp hy_u).2]
    have hspan := S.horiz_x_in_face_span he hmem
    rcases S.same_depth_x_sep hne_uc hdep with hsep | hsep <;>
      linarith [S.xTarget_left_add_stepX_le_center d.snd, S.xCenter_add_stepX_le_right d.snd,
        S.L.stepX_pos]
private lemma vPort_point_notMem_horiz {u : Φ.Face} {e q : Φ.dualGraph.Dart}
    (he : e = S.L.rightDart u ∨ e = S.L.leftDart u) (hq : ¬ S.L.isTreeDart q)
    {y : ℝ} (hhi : y < S.L.yCenter q.fst + S.R_ring) :
    (⟨S.L.xSlot q, y⟩ : ℂ) ∉ openSegment ℝ (S.zBridge e 1) (S.zBridge e 2) := fun hmem ↦ by
  have hb := S.horiz_bounds he hmem
  have hy_u : |y - S.L.yCenter u| < S.R_ring := by
    rw [show y = (S.zBridge e 1).im from hb.1]; exact S.zBridge_one_im_bounds he
  have hlt_iff : ∀ a b : ℕ, S.L.cwSign * S.L.stepX * (b : ℝ) < S.L.cwSign * S.L.stepX * (a : ℝ) →
      a < b := fun a b h ↦ by
    rw [S.cw_neg] at h; exact_mod_cast (by nlinarith [S.L.stepX_pos] : (a : ℝ) < (b : ℝ))
  have hbet : (S.L.targetIdx e < 2 * (S.L.contourIdx q : ℕ) ∧
        2 * (S.L.contourIdx q : ℕ) < S.L.xCenterIdx u) ∨
      (S.L.xCenterIdx u < 2 * (S.L.contourIdx q : ℕ) ∧
        2 * (S.L.contourIdx q : ℕ) < S.L.targetIdx e) := by
    rcases he with rfl | rfl
    · have h := hb.2.2.1 rfl; have h12 := lt_trans h.1 h.2.1
      exact Or.inl
        ⟨hlt_iff _ _ (by simpa [TreeBoxLayout.xSlot_def, TreeBoxLayout.xTarget_def] using h.2.2),
         hlt_iff _ _ (by simpa [TreeBoxLayout.xSlot_def, TreeBoxLayout.xCenter_def] using h12)⟩
    · have h := hb.2.2.2 rfl; have h12 := lt_trans h.2.1 h.2.2
      exact Or.inr
        ⟨hlt_iff _ _ (by simpa [TreeBoxLayout.xSlot_def, TreeBoxLayout.xCenter_def] using h12),
         hlt_iff _ _ (by simpa [TreeBoxLayout.xSlot_def, TreeBoxLayout.xTarget_def] using h.1)⟩
  have hy_sep := S.yCenter_sep_of_depth_lt (S.L.port_depth_gt_of_between he hq hbet)
  have hY := S.stepY_eq; linarith [(abs_lt.mp hy_u).1, S.R_ring_lt_radius, S.L.radius_pos]
/-! #### 2C. Vertex/edge classification and straight-line planarity of `S.pos` -/
private lemma eq_distDart_of_isParentDart {e : Φ.dualGraph.Dart} (hp : S.L.isParentDart e) :
    e = S.L.distDart e.fst := by
  have hp' := (S.L.isParentDart_iff e).mp hp
  have hne : e.fst ≠ S.L.root := fun h ↦ by rw [h, TreeBoxLayout.depth_root] at hp'; omega
  rw [S.L.distDart_of_ne_root hne]; exact S.L.eq_parentDart_of_isParentDart hne rfl hp
private lemma eq_distDart_root_of_not_parent {e : Φ.dualGraph.Dart} (hnp : ¬ S.L.isParentDart e)
    (hd : e = S.L.distDart e.fst) : e = S.L.distDart S.L.root := by
  by_cases hr : e.fst = S.L.root
  · rwa [hr] at hd
  · rw [S.L.distDart_of_ne_root hr] at hd; exact absurd (hd ▸ S.L.isParentDart_parentDart hr) hnp
private lemma isChildDart_unique_snd {d₁ d₂ : Φ.dualGraph.Dart}
    (h₁ : S.L.isChildDart d₁) (h₂ : S.L.isChildDart d₂) (hs : d₁.snd = d₂.snd) : d₁ = d₂ := by
  have hc := S.child_snd_ne_root h₁
  have heq : d₁.symm = d₂.symm := by
    rw [S.L.eq_parentDart_of_isParentDart hc rfl ((S.L.isParentDart_symm_iff d₁).mpr h₁),
      S.L.eq_parentDart_of_isParentDart hc hs.symm ((S.L.isParentDart_symm_iff d₂).mpr h₂)]
  simpa [Dart.symm_symm] using congrArg Dart.symm heq
private noncomputable def dropYTop (e : Φ.dualGraph.Dart) : ℝ :=
  @ite ℝ (e = S.L.distDart S.L.root) (Classical.propDecidable _)
    (S.L.yCenter S.L.root - S.L.radius) (S.zBridge e 1).im
private lemma dropYTop_of_eq {e : Φ.dualGraph.Dart} (h : e = S.L.distDart S.L.root) :
    S.dropYTop e = S.L.yCenter S.L.root - S.L.radius := by
  simp only [dropYTop, ite_eq_left_iff]; exact fun hn ↦ absurd h hn
private lemma dropYTop_of_ne {e : Φ.dualGraph.Dart} (h : e ≠ S.L.distDart S.L.root) :
    S.dropYTop e = (S.zBridge e 1).im := by
  simp only [dropYTop, ite_eq_right_iff]; exact fun he ↦ absurd he h
private lemma zBridge_two_of_not_parent {e : Φ.dualGraph.Dart} (hnp : ¬ S.L.isParentDart e) :
    S.zBridge e 2 = ⟨S.L.xTarget e, S.dropYTop e⟩ := by
  by_cases hr : e = S.L.distDart S.L.root
  · have hfs : faceSign S.L S.L.root = -1 := faceSign_root S.L
    rw [S.dropYTop_of_eq hr, hr, S.xTarget_eq_xCenter_of_dist_root, S.zBridge_two_dist S.L.root,
      hfs]; apply Complex.ext <;> simp; ring
  · exact (S.zBridge_two_side (fun h ↦ hr (S.eq_distDart_root_of_not_parent hnp h))).trans
      (by rw [S.dropYTop_of_ne hr])
private lemma dropYTop_bounds_of_not_parent {e : Φ.dualGraph.Dart} (hnp : ¬ S.L.isParentDart e) :
    S.L.yCenter e.fst - S.L.radius ≤ S.dropYTop e ∧ S.dropYTop e < S.L.yCenter e.fst + S.R_ring ∧
      (e = S.L.distDart S.L.root → S.dropYTop e = S.L.yCenter S.L.root - S.L.radius) := by
  by_cases hr : e = S.L.distDart S.L.root
  · have hf : e.fst = S.L.root := by rw [hr, S.L.distDart_fst]
    rw [S.dropYTop_of_eq hr, hf]
    exact ⟨le_rfl, by linarith [S.L.radius_pos, S.R_ring_pos], fun _ ↦ rfl⟩
  · have hside : e = S.L.rightDart e.fst ∨ e = S.L.leftDart e.fst := by
      rcases S.L.dart_eq_dist_or_right_or_left e with h | h | h
      exacts [absurd (S.eq_distDart_root_of_not_parent hnp h) hr, Or.inl h, Or.inr h]
    have him := abs_lt.mp (S.zBridge_one_im_bounds hside); rw [S.dropYTop_of_ne hr]
    exact ⟨by linarith [S.R_ring_lt_radius], by linarith, fun h ↦ absurd h hr⟩
private lemma not_parent_of_child {d : Φ.dualGraph.Dart} (hd : S.L.isChildDart d) :
    ¬ S.L.isParentDart d := fun hp ↦ by
  have := (S.L.isParentDart_iff d).mp hp; have := (S.L.isChildDart_iff d).mp hd; omega
private lemma zBridge_two_child {d : Φ.dualGraph.Dart} (hd : S.L.isChildDart d) :
    S.zBridge d 2 = ⟨S.L.xCenter d.snd, S.dropYTop d⟩ := by
  rw [S.zBridge_two_of_not_parent (S.not_parent_of_child hd),
    S.L.xTarget_of_isTree ((S.L.isChildDart_iff d).mp hd).1]
private lemma dropYTop_child_bounds {d : Φ.dualGraph.Dart} (hd : S.L.isChildDart d) :
    S.L.yCenter d.snd + 3 * S.L.radius < S.dropYTop d ∧
      S.dropYTop d < S.L.yCenter d.fst + S.R_ring ∧
      (d = S.L.distDart S.L.root → S.dropYTop d = S.L.yCenter S.L.root - S.L.radius) := by
  have hb := S.dropYTop_bounds_of_not_parent (S.not_parent_of_child hd)
  have hdy := S.yCenter_child_eq hd; have hY := S.stepY_eq
  exact ⟨by linarith [S.L.radius_pos], hb.2.1, hb.2.2⟩
private lemma zBridge_two_port {q : Φ.dualGraph.Dart} (hq : ¬ S.L.isTreeDart q) :
    S.zBridge q 2 = ⟨S.L.xSlot q, S.dropYTop q⟩ := by
  rw [S.zBridge_two_of_not_parent (fun hp ↦ hq ((S.L.isParentDart_iff q).mp hp).1),
    S.L.xTarget_of_not_isTree hq]
private lemma dropYTop_port_bounds {q : Φ.dualGraph.Dart} (hq : ¬ S.L.isTreeDart q) :
    S.L.archY q < S.dropYTop q ∧ S.dropYTop q < S.L.yCenter q.fst + S.R_ring ∧
      (q = S.L.distDart S.L.root → S.dropYTop q = S.L.yCenter S.L.root - S.L.radius) := by
  have hb := S.dropYTop_bounds_of_not_parent (fun hp ↦ hq ((S.L.isParentDart_iff q).mp hp).1)
  exact ⟨by linarith [S.L.archY_lt_yCenter_sub q q.fst], hb.2.1, hb.2.2⟩
private lemma norm_ray_sub {u : Φ.Face} {e : Φ.dualGraph.Dart} {t : ℝ} (ht : 0 ≤ t) :
    ‖S.iso.zFace u + (t : ℂ) * S.dir e - S.iso.zFace u‖ = t := by
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht, S.norm_dir e,
    mul_one]
private lemma norm_zBridge_zero (e : Φ.dualGraph.Dart) :
    ‖S.zBridge e 0 - S.iso.zFace e.fst‖ < S.R_tri := by
  obtain ⟨h_e, hp, hlt, hzp⟩ := S.zPort_spoke e
  rw [show S.zBridge e 0 = S.iso.zPort hsd e from rfl, hzp, S.norm_ray_sub hp.le]; exact hlt
private lemma box_eq_of_mem {u₁ u₂ : Φ.Face} {z : ℂ} (h1 : z ∈ S.L.closedBox u₁)
    (h2 : z ∈ S.L.closedBox u₂) : u₁ = u₂ := by
  by_contra h; exact Set.disjoint_left.mp (S.L.closedBox_disjoint h) h1 h2
private lemma vTree_pt_eq {d₁ d₂ : Φ.dualGraph.Dart} {y₁ y₂ : ℝ} (h₁ : S.L.isChildDart d₁)
    (h₂ : S.L.isChildDart d₂) (h : (⟨S.L.xCenter d₁.snd, y₁⟩ : ℂ) = ⟨S.L.xCenter d₂.snd, y₂⟩) :
    d₁ = d₂ ∧ y₁ = y₂ :=
  ⟨S.isChildDart_unique_snd h₁ h₂ (by
    by_contra hne; exact S.xCenter_ne_of_ne_root (S.child_snd_ne_root h₁)
      (S.child_snd_ne_root h₂) hne (congrArg Complex.re h)), congrArg Complex.im h⟩
private lemma vPort_pt_eq {q₁ q₂ : Φ.dualGraph.Dart} {y₁ y₂ : ℝ}
    (h : (⟨S.L.xSlot q₁, y₁⟩ : ℂ) = ⟨S.L.xSlot q₂, y₂⟩) : q₁ = q₂ ∧ y₁ = y₂ :=
  ⟨by by_contra hne; exact S.xSlot_ne_of_ne hne (congrArg Complex.re h), congrArg Complex.im h⟩
private lemma archY_notMem_closedBox {u : Φ.Face} {z : ℂ} (a : Φ.dualGraph.Dart)
    (hz : z.im = S.L.archY a) : z ∉ S.L.closedBox u := fun hbox ↦ by
  have := (abs_le.mp ((TreeBoxLayout.mem_closedBox_iff _ _ _).mp hbox).2).1
  linarith [S.L.archY_lt_yCenter_sub a u]
private lemma archY_notMem_horiz {u : Φ.Face} {e : Φ.dualGraph.Dart}
    (he : e = S.L.rightDart u ∨ e = S.L.leftDart u) (a : Φ.dualGraph.Dart) {z : ℂ}
    (hz : z.im = S.L.archY a) : z ∉ openSegment ℝ (S.zBridge e 1) (S.zBridge e 2) := fun hmem ↦ by
  have him := (abs_lt.mp ((S.horiz_bounds he hmem).1 ▸ S.zBridge_one_im_bounds he)).1
  linarith [S.L.archY_lt_yCenter_sub a u, S.R_ring_lt_radius]

private lemma ray_dir_inj {u : Φ.Face} {e₁ e₂ : Φ.dualGraph.Dart} {t₁ t₂ : ℝ}
    (hf₁ : e₁.fst = u) (hf₂ : e₂.fst = u) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (heq : S.iso.zFace u + (t₁ : ℂ) * S.dir e₁ = S.iso.zFace u + (t₂ : ℂ) * S.dir e₂) :
    e₁ = e₂ ∧ t₁ = t₂ := by
  have ht_eq : t₁ = t₂ := by
    have h1 := congrArg (fun z : ℂ ↦ ‖z - S.iso.zFace u‖) heq
    rwa [S.norm_ray_sub ht₁.le, S.norm_ray_sub ht₂.le] at h1
  have hre := congrArg Complex.re heq
  have hs₁ := S.ray_re_sign (u := u) (e := e₁) ht₁
  have hs₂ := S.ray_re_sign (u := u) (e := e₂) ht₂
  refine ⟨?_, ht_eq⟩
  rcases S.L.dart_eq_dist_or_right_or_left e₁ with h1 | h1 | h1 <;> rw [hf₁] at h1 <;>
    rcases S.L.dart_eq_dist_or_right_or_left e₂ with h2 | h2 | h2 <;> rw [hf₂] at h2 <;> first
    | exact h1.trans h2.symm | linarith [hs₁.1 h1, hs₂.2.1 h2] | linarith [hs₁.1 h1, hs₂.2.2 h2]
    | linarith [hs₁.2.1 h1, hs₂.1 h2] | linarith [hs₁.2.1 h1, hs₂.2.2 h2]
    | linarith [hs₁.2.2 h1, hs₂.1 h2] | linarith [hs₁.2.2 h1, hs₂.2.1 h2]
private lemma zBridge_two_dist_ray (u : Φ.Face) :
    S.zBridge (S.L.distDart u) 2 = S.iso.zFace u + (S.L.radius : ℂ) * S.dir (S.L.distDart u) := by
  rw [S.zBridge_two_dist u, S.zFace_eq u, (S.dir_signs u).1]
  apply Complex.ext <;> simp [mul_comm]
private def VertInBox (S : RoutingSetup Φ htri ho hχ hsd x n)
    (v : Φ.Face ⊕ (Φ.dualGraph.Dart × Fin 4)) : Prop :=
  ∃ (u : Φ.Face) (r : ℝ), 0 ≤ r ∧ r ≤ S.L.radius ∧
    S.pos v ∈ S.L.closedBox u ∧ ‖S.pos v - S.iso.zFace u‖ = r ∧
    ((v = Sum.inl u ∧ r = 0) ∨ (∃ e : Φ.dualGraph.Dart, e.fst = u ∧
      ((v = Sum.inr (e, 0) ∧ 0 < r ∧ r < S.R_tri ∧
          S.pos v = S.iso.zFace u + (r : ℂ) * S.dir e) ∨
       (v = Sum.inr (e, 1) ∧ r = S.R_ring ∧ S.pos v = S.iso.zFace u + (r : ℂ) * S.dir e) ∨
       (v = Sum.inr (e, 2) ∧ e = S.L.distDart u ∧ r = S.L.radius ∧
          S.pos v = S.iso.zFace u + (r : ℂ) * S.dir e))))
private def VertOnTree (S : RoutingSetup Φ htri ho hχ hsd x n)
    (v : Φ.Face ⊕ (Φ.dualGraph.Dart × Fin 4)) : Prop :=
  ∃ (d : Φ.dualGraph.Dart) (y : ℝ), S.L.isChildDart d ∧
    S.pos v = ⟨S.L.xCenter d.snd, y⟩ ∧
    S.L.yCenter d.snd + S.L.radius < y ∧ y < S.L.yCenter d.fst + S.R_ring ∧
    (d = S.L.distDart S.L.root → y < S.L.yCenter S.L.root - S.L.radius) ∧
    ((v = Sum.inr (d.symm, 3) ∧ y = S.L.yCenter d.snd + 2 * S.L.radius) ∨
      (v = Sum.inr (d, 3) ∧ y = S.L.yCenter d.snd + 3 * S.L.radius) ∨
      (v = Sum.inr (d, 2) ∧ d ≠ S.L.distDart S.L.root ∧ y = S.dropYTop d))
private def VertOnPortTop (S : RoutingSetup Φ htri ho hχ hsd x n)
    (v : Φ.Face ⊕ (Φ.dualGraph.Dart × Fin 4)) : Prop :=
  ∃ q : Φ.dualGraph.Dart, ¬ S.L.isTreeDart q ∧
    q ≠ S.L.distDart S.L.root ∧ v = Sum.inr (q, 2) ∧
    S.pos v = ⟨S.L.xSlot q, S.dropYTop q⟩
private def VertOnPortBot (S : RoutingSetup Φ htri ho hχ hsd x n)
    (v : Φ.Face ⊕ (Φ.dualGraph.Dart × Fin 4)) : Prop :=
  ∃ q : Φ.dualGraph.Dart, ¬ S.L.isTreeDart q ∧
    v = Sum.inr (q, 3) ∧ S.pos v = ⟨S.L.xSlot q, S.L.archY q⟩
/-- Four disjoint geometric regions partitioning all vertices of `dualSubGraph Φ 3`. -/
private def VertKind (S : RoutingSetup Φ htri ho hχ hsd x n)
    (v : Φ.Face ⊕ (Φ.dualGraph.Dart × Fin 4)) : Prop :=
  S.VertInBox v ∨ S.VertOnTree v ∨ S.VertOnPortTop v ∨ S.VertOnPortBot v
private lemma vert_classify (v : Φ.Face ⊕ (Φ.dualGraph.Dart × Fin 4)) : S.VertKind v := by
  rcases v with u | ⟨e, i⟩
  · have hmem := S.ray_mem_closedBox (u := u) (e := S.L.distDart u) le_rfl S.L.radius_pos.le
    exact Or.inl ⟨u, 0, le_rfl, S.L.radius_pos.le, by simpa [pos] using hmem, by simp [pos],
      Or.inl ⟨rfl, rfl⟩⟩
  · fin_cases i
    · obtain ⟨h_e, hp, hlt, hzp⟩ := S.zPort_spoke e
      exact Or.inl ⟨e.fst, h_e, hp.le, hlt.le.trans S.R_tri_lt_radius.le,
        by change S.iso.zPort hsd e ∈ _; rw [hzp]
           exact S.ray_mem_closedBox hp.le (hlt.le.trans S.R_tri_lt_radius.le),
        by change ‖S.iso.zPort hsd e - _‖ = _; rw [hzp, S.norm_ray_sub hp.le],
        Or.inr ⟨e, rfl, Or.inl ⟨rfl, hp, hlt, hzp⟩⟩⟩
    · exact Or.inl ⟨e.fst, S.R_ring, S.R_ring_pos.le, S.R_ring_lt_radius.le,
        S.ray_mem_closedBox S.R_ring_pos.le S.R_ring_lt_radius.le,
        S.norm_ray_sub S.R_ring_pos.le, Or.inr ⟨e, rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩⟩
    · by_cases hd : e = S.L.distDart e.fst
      · have hray : S.zBridge e 2 = S.iso.zFace e.fst + (S.L.radius : ℂ) * S.dir e := by
          conv_lhs => rw [hd]; rw [S.zBridge_two_dist_ray e.fst, ← hd]
        exact Or.inl ⟨e.fst, S.L.radius, S.L.radius_pos.le, le_rfl,
          by change S.zBridge e 2 ∈ _; rw [hray]
             exact S.ray_mem_closedBox S.L.radius_pos.le le_rfl,
          by change ‖S.zBridge e 2 - _‖ = _; rw [hray, S.norm_ray_sub S.L.radius_pos.le],
          Or.inr ⟨e, rfl, Or.inr (Or.inr ⟨rfl, hd, rfl, hray⟩)⟩⟩
      · have hnr : e ≠ S.L.distDart S.L.root := fun h ↦
          hd (by have hf : e.fst = S.L.root := (by rw [h, S.L.distDart_fst]); rwa [hf])
        by_cases htr : S.L.isTreeDart e
        · rcases S.L.isChildDart_or_isParentDart htr with hch | hp
          · exact Or.inr (Or.inl ⟨e, S.dropYTop e, hch, S.zBridge_two_child hch,
              by linarith [(S.dropYTop_child_bounds hch).1, S.L.radius_pos],
              (S.dropYTop_child_bounds hch).2.1, fun h ↦ absurd h hnr,
              Or.inr (Or.inr ⟨rfl, hnr, rfl⟩)⟩)
          · exact absurd (S.eq_distDart_of_isParentDart hp) hd
        · exact Or.inr (Or.inr (Or.inl ⟨e, htr, hnr, rfl, S.zBridge_two_port htr⟩))
    · by_cases htr : S.L.isTreeDart e
      · have hY := S.stepY_eq; have hR := S.L.radius_pos
        rcases S.L.isChildDart_or_isParentDart htr with hch | hp
        · have hdy := S.yCenter_child_eq hch
          exact Or.inr (Or.inl ⟨e, S.L.yCenter e.snd + 3 * S.L.radius, hch,
            S.zBridge_three_child hch, by linarith, by linarith [S.R_ring_pos],
            fun h ↦ by
              have hf : e.fst = S.L.root := by rw [h, S.L.distDart_fst]
              rw [hf] at hdy; linarith,
            Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)
        · have hch : S.L.isChildDart e.symm := (S.L.isChildDart_symm_iff e).mpr hp
          have hdy : S.L.yCenter e.fst = S.L.yCenter e.snd - S.L.stepY := S.yCenter_child_eq hch
          exact Or.inr (Or.inl ⟨e.symm, S.L.yCenter e.fst + 2 * S.L.radius, hch,
            S.zBridge_three_parent hp, by change S.L.yCenter e.fst + S.L.radius < _; linarith,
            by change _ < S.L.yCenter e.snd + _; linarith [S.R_ring_pos],
            fun h ↦ by
              have hf : e.snd = S.L.root := (congrArg (·.fst) h).trans (S.L.distDart_fst S.L.root)
              rw [hf] at hdy; linarith,
            Or.inl ⟨by simp [Dart.symm_symm], rfl⟩⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨e, htr, rfl, S.zBridge_three_port htr⟩))
private lemma pos_injective : Function.Injective S.pos := by
  intro v₁ v₂ heq
  have h1 := S.vert_classify v₁; have h2 := S.vert_classify v₂
  have hR := S.L.radius_pos; have hRr := S.R_ring_lt_radius; have hTr := S.R_tri_lt_R_ring
  rcases h1 with ⟨u₁, r₁, _, _, hb1, hn1, hs1⟩ | ⟨d₁, y₁, hd₁, hp₁, hlo₁, hhi₁, hrt₁, hs1⟩ |
      ⟨q₁, hq₁, hnd₁, hv₁, hp₁⟩ | ⟨q₁, hq₁, hv₁, hp₁⟩
  · rcases h2 with ⟨u₂, r₂, _, _, hb2, hn2, hs2⟩ | ⟨d₂, _, hd₂, hp₂, hlo₂, hhi₂, hrt₂, _⟩ |
        ⟨_, _, hnd₂, _, hp₂⟩ | ⟨q₂, _, _, hp₂⟩
    · obtain rfl := S.box_eq_of_mem hb1 (heq ▸ hb2)
      obtain rfl : r₁ = r₂ := by rw [← hn1, ← hn2, heq]
      rcases hs1 with ⟨rfl, rfl⟩ | ⟨e₁, hf₁, hs1'⟩ <;> rcases hs2 with ⟨rfl, h0⟩ | ⟨e₂, hf₂, hs2'⟩
      · rfl
      · rcases hs2' with ⟨_, hp, _⟩ | ⟨_, hr, _⟩ | ⟨_, _, hr, _⟩ <;> linarith [S.R_ring_pos]
      · rcases hs1' with ⟨_, hp, _⟩ | ⟨_, hr, _⟩ | ⟨_, _, hr, _⟩ <;> linarith [S.R_ring_pos]
      · rcases hs1' with ⟨rfl, hp1, ht1, hq1⟩ | ⟨rfl, rfl, hq1⟩ | ⟨rfl, _, rfl, hq1⟩ <;>
        rcases hs2' with ⟨rfl, hp2, ht2, hq2⟩ | ⟨rfl, hr2, hq2⟩ | ⟨rfl, _, hr2, hq2⟩ <;> first
        | exact congrArg (fun d ↦ Sum.inr (d, _))
            (S.ray_dir_inj hf₁ hf₂ (by linarith [S.R_ring_pos]) (by linarith [S.R_ring_pos])
              (hq1.symm.trans (heq.trans hq2))).1
        | linarith
    · exact absurd (hp₂ ▸ heq ▸ hb1) (S.vTree_point_notMem_closedBox hd₂ hlo₂ hhi₂ hrt₂ u₁)
    · exact absurd (hp₂ ▸ heq ▸ hb1) (S.vPort_point_notMem_closedBox (fun h ↦ absurd h hnd₂) u₁)
    · exact absurd (heq ▸ hb1) (S.archY_notMem_closedBox q₂ (by rw [hp₂]))
  · rcases h2 with ⟨u₂, _, _, _, hb2, _, _⟩ | ⟨d₂, y₂, hd₂, hp₂, _, _, _, hs2⟩ |
        ⟨q₂, _, _, _, hp₂⟩ | ⟨q₂, _, _, hp₂⟩
    · exact absurd (hp₁ ▸ heq.symm ▸ hb2) (S.vTree_point_notMem_closedBox hd₁ hlo₁ hhi₁ hrt₁ u₂)
    · obtain ⟨rfl, rfl⟩ := S.vTree_pt_eq hd₁ hd₂ (hp₁.symm.trans (heq.trans hp₂))
      have htop := (S.dropYTop_child_bounds hd₁).1
      rcases hs1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, _, h1⟩ <;>
        rcases hs2 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, _, h2⟩ <;> first | rfl | linarith
    · exact absurd (congrArg Complex.re (hp₁.symm.trans (heq.trans hp₂)))
        (S.xCenter_ne_xSlot (S.child_snd_ne_root hd₁) q₂)
    · exact absurd (congrArg Complex.re (hp₁.symm.trans (heq.trans hp₂)))
        (S.xCenter_ne_xSlot (S.child_snd_ne_root hd₁) q₂)
  · rcases h2 with ⟨u₂, _, _, _, hb2, _, _⟩ | ⟨d₂, _, hd₂, hp₂, _, _, _, _⟩ |
        ⟨q₂, _, _, hv₂, hp₂⟩ | ⟨q₂, _, _, hp₂⟩
    · exact absurd (hp₁ ▸ heq.symm ▸ hb2)
        (S.vPort_point_notMem_closedBox (fun h ↦ absurd h hnd₁) u₂)
    · exact absurd (congrArg Complex.re (hp₂.symm.trans (heq.symm.trans hp₁)))
        (S.xCenter_ne_xSlot (S.child_snd_ne_root hd₂) q₁)
    · obtain ⟨rfl, _⟩ := S.vPort_pt_eq (hp₁.symm.trans (heq.trans hp₂)); rw [hv₁, hv₂]
    · obtain ⟨rfl, hy⟩ := S.vPort_pt_eq (hp₁.symm.trans (heq.trans hp₂))
      linarith [(S.dropYTop_port_bounds hq₁).1]
  · rcases h2 with ⟨u₂, _, _, _, hb2, _, _⟩ | ⟨d₂, _, hd₂, hp₂, _, _, _, _⟩ |
        ⟨q₂, _, _, _, hp₂⟩ | ⟨q₂, _, hv₂, hp₂⟩
    · exact absurd (heq.symm ▸ hb2) (S.archY_notMem_closedBox q₁ (by rw [hp₁]))
    · exact absurd (congrArg Complex.re (hp₂.symm.trans (heq.symm.trans hp₁)))
        (S.xCenter_ne_xSlot (S.child_snd_ne_root hd₂) q₁)
    · obtain ⟨rfl, hy⟩ := S.vPort_pt_eq (hp₁.symm.trans (heq.trans hp₂))
      linarith [(S.dropYTop_port_bounds hq₁).1]
    · obtain ⟨rfl, _⟩ := S.vPort_pt_eq (hp₁.symm.trans (heq.trans hp₂)); rw [hv₁, hv₂]
private def InBoxEdge (ed : Sym2 (Φ.Face ⊕ (Φ.dualGraph.Dart × Fin 4))) (s : Set ℂ)
    (u : Φ.Face) (e : Φ.dualGraph.Dart) (k : Fin 3) : Prop :=
  e.fst = u ∧
    ((k = 0 ∧ ed = s(Sum.inl u, Sum.inr (e, 0))) ∨
     (k = 1 ∧ ed = s(Sum.inr (e, 0), Sum.inr (e, 1))) ∨
     (k = 2 ∧ e = S.L.distDart u ∧ ed = s(Sum.inr (e, 1), Sum.inr (e, 2)))) ∧
    ∀ z ∈ s, ∃ t : ℝ, 0 < t ∧ t < S.L.radius ∧ z = S.iso.zFace u + (t : ℂ) * S.dir e ∧
      (k = 0 → t < ‖S.zBridge e 0 - S.iso.zFace u‖) ∧
      (k = 1 → ‖S.zBridge e 0 - S.iso.zFace u‖ < t ∧ t < S.R_ring) ∧
      (k = 2 → e = S.L.distDart u ∧ S.R_ring < t)
private def VTreeEdge (ed : Sym2 (Φ.Face ⊕ (Φ.dualGraph.Dart × Fin 4))) (s : Set ℂ)
    (d : Φ.dualGraph.Dart) (k : Fin 3) : Prop :=
  S.L.isChildDart d ∧
    ((k = 0 ∧ ed = s(Sum.inr (d.symm, 2), Sum.inr (d.symm, 3))) ∨
     (k = 1 ∧ ed = s(Sum.inr (d.symm, 3), Sum.inr (d, 3))) ∨
     (k = 2 ∧ ed = s(Sum.inr (d, 2), Sum.inr (d, 3)))) ∧
    ∀ z ∈ s, ∃ y : ℝ, z = ⟨S.L.xCenter d.snd, y⟩ ∧ S.L.yCenter d.snd + S.L.radius < y ∧
      y < S.dropYTop d ∧ (k = 0 → y < S.L.yCenter d.snd + 2 * S.L.radius) ∧
      (k = 1 → S.L.yCenter d.snd + 2 * S.L.radius < y ∧ y < S.L.yCenter d.snd + 3 * S.L.radius) ∧
      (k = 2 → S.L.yCenter d.snd + 3 * S.L.radius < y)
private def EdgeInBox (S : RoutingSetup Φ htri ho hχ hsd x n)
    (ed : Sym2 (Φ.Face ⊕ (Φ.dualGraph.Dart × Fin 4))) (s : Set ℂ) : Prop :=
  ∃ (u : Φ.Face) (e : Φ.dualGraph.Dart) (k : Fin 3), S.InBoxEdge ed s u e k
private def EdgeHoriz (S : RoutingSetup Φ htri ho hχ hsd x n)
    (ed : Sym2 (Φ.Face ⊕ (Φ.dualGraph.Dart × Fin 4))) (s : Set ℂ) : Prop :=
  ∃ (u : Φ.Face) (e : Φ.dualGraph.Dart),
    (e = S.L.rightDart u ∨ e = S.L.leftDart u) ∧
    ed = s(Sum.inr (e, 1), Sum.inr (e, 2)) ∧
    s = openSegment ℝ (S.zBridge e 1) (S.zBridge e 2)
private def EdgeVTree (S : RoutingSetup Φ htri ho hχ hsd x n)
    (ed : Sym2 (Φ.Face ⊕ (Φ.dualGraph.Dart × Fin 4))) (s : Set ℂ) : Prop :=
  ∃ (d : Φ.dualGraph.Dart) (k : Fin 3), S.VTreeEdge ed s d k
private def EdgeVPort (S : RoutingSetup Φ htri ho hχ hsd x n)
    (ed : Sym2 (Φ.Face ⊕ (Φ.dualGraph.Dart × Fin 4))) (s : Set ℂ) : Prop :=
  ∃ q : Φ.dualGraph.Dart, ¬ S.L.isTreeDart q ∧
    ed = s(Sum.inr (q, 2), Sum.inr (q, 3)) ∧
    s = openSegment ℝ (⟨S.L.xSlot q, S.L.archY q⟩ : ℂ) ⟨S.L.xSlot q, S.dropYTop q⟩
private def EdgeArch (S : RoutingSetup Φ htri ho hχ hsd x n)
    (ed : Sym2 (Φ.Face ⊕ (Φ.dualGraph.Dart × Fin 4))) (s : Set ℂ) : Prop :=
  ∃ a : Φ.dualGraph.Dart, ¬ S.L.isTreeDart a ∧
    ed = s(Sum.inr (a, 3), Sum.inr (a.symm, 3)) ∧
    s = openSegment ℝ (⟨S.L.xSlot a, S.L.archY a⟩ : ℂ) ⟨S.L.xSlot a.symm, S.L.archY a⟩
/-- Five pairwise-disjoint geometric families covering every open edge of `dualSubGraph Φ 3`. -/
private def EdgeKind (S : RoutingSetup Φ htri ho hχ hsd x n)
    (ed : Sym2 (Φ.Face ⊕ (Φ.dualGraph.Dart × Fin 4))) (s : Set ℂ) : Prop :=
  S.EdgeInBox ed s ∨ S.EdgeHoriz ed s ∨ S.EdgeVTree ed s ∨ S.EdgeVPort ed s ∨ S.EdgeArch ed s
private lemma edge_classify {a b : Φ.Face ⊕ (Φ.dualGraph.Dart × Fin 4)}
    (hadj : (dualSubGraph Φ 3).Adj a b) :
    S.EdgeKind s(a, b) (openSegment ℝ (S.pos a) (S.pos b)) := by
  have hvert : ∀ {x y₁ y₂ : ℝ}, y₁ < y₂ →
      ∀ z ∈ openSegment ℝ (⟨x, y₁⟩ : ℂ) ⟨x, y₂⟩, ∃ y : ℝ, z = ⟨x, y⟩ ∧ y₁ < y ∧ y < y₂ :=
    fun {x y₁ y₂} hlt z hz ↦ ⟨z.im, Complex.ext
      (openSegment_re_eq (a := (⟨x, y₁⟩ : ℂ)) (b := ⟨x, y₂⟩) rfl hz) rfl,
      openSegment_im_mem_Ioo hlt hz⟩
  have hmk0 : ∀ e : Φ.dualGraph.Dart, S.EdgeKind s(Sum.inl e.fst, Sum.inr (e, 0))
      (openSegment ℝ (S.pos (Sum.inl e.fst)) (S.pos (Sum.inr (e, 0)))) := fun e ↦ by
    obtain ⟨h_e, hp, hlt, hzp⟩ := S.zPort_spoke e
    have hn0 : ‖S.zBridge e 0 - S.iso.zFace e.fst‖ = h_e := by
      rw [show S.zBridge e 0 = S.iso.zPort hsd e from rfl, hzp, S.norm_ray_sub hp.le]
    refine Or.inl ⟨e.fst, e, 0, ⟨rfl, Or.inl ⟨rfl, rfl⟩, fun z ⟨s, t, hs, ht, hst, hz⟩ ↦ ?_⟩⟩
    rw [← hz]; refine ⟨t * h_e, mul_pos ht hp, by nlinarith [S.R_tri_lt_radius], ?_,
      fun _ ↦ by rw [hn0]; nlinarith, fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
    rw [show S.pos (Sum.inl e.fst) = S.iso.zFace e.fst from rfl,
      show S.pos (Sum.inr (e, 0)) = S.iso.zPort hsd e from rfl, hzp]
    simp only [Complex.real_smul, Complex.ofReal_mul]
    linear_combination S.iso.zFace e.fst * (by exact_mod_cast hst : (s : ℂ) + (t : ℂ) = 1)
  have hmk_step : ∀ (e : Φ.dualGraph.Dart) (i : Fin 3),
      S.EdgeKind s(Sum.inr (e, i.castSucc), Sum.inr (e, i.succ))
        (openSegment ℝ (S.zBridge e i.castSucc) (S.zBridge e i.succ)) := fun e i ↦ by
    fin_cases i
    · change S.EdgeKind s(Sum.inr (e, 0), Sum.inr (e, 1))
        (openSegment ℝ (S.zBridge e 0) (S.zBridge e 1))
      refine Or.inl ⟨e.fst, e, 1, ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), fun z hz ↦ ?_⟩⟩
      obtain ⟨t, ht0, htR, hzeq, hgt⟩ := S.norm_sub_zFace_of_openSegment_inner e hz
      exact ⟨t, ht0, htR.trans S.R_ring_lt_radius, hzeq,
        fun h ↦ absurd h (by decide), fun _ ↦ ⟨hgt, htR⟩, fun h ↦ absurd h (by decide)⟩
    · change S.EdgeKind s(Sum.inr (e, 1), Sum.inr (e, 2))
        (openSegment ℝ (S.zBridge e 1) (S.zBridge e 2))
      by_cases hd : e = S.L.distDart e.fst
      · refine Or.inl ⟨e.fst, e, 2, ⟨rfl, Or.inr (Or.inr ⟨rfl, hd, rfl⟩),
          fun z ⟨s, t, hs, ht, hst, hz⟩ ↦ ?_⟩⟩
        rw [← hz]
        have hray2 : S.zBridge e 2 = S.iso.zFace e.fst + (S.L.radius : ℂ) * S.dir e := by
          conv_lhs => rw [hd]; rw [S.zBridge_two_dist_ray e.fst, ← hd]
        refine ⟨s * S.R_ring + t * S.L.radius, by nlinarith [S.R_ring_pos, S.L.radius_pos],
          by linarith [mul_lt_mul_of_pos_left S.R_ring_lt_radius hs,
            (by linear_combination S.L.radius * hst : s * S.L.radius + t * S.L.radius =
              S.L.radius)], ?_, fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
          fun _ ↦ ⟨hd, by linarith [mul_lt_mul_of_pos_left S.R_ring_lt_radius ht,
            (by linear_combination S.R_ring * hst : s * S.R_ring + t * S.R_ring = S.R_ring)]⟩⟩
        rw [show S.zBridge e 1 = S.iso.zFace e.fst + (S.R_ring : ℂ) * S.dir e from rfl, hray2]
        simp only [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]
        linear_combination S.iso.zFace e.fst * (by exact_mod_cast hst : (s : ℂ) + (t : ℂ) = 1)
      · exact Or.inr (Or.inl ⟨e.fst, e,
          (by rcases S.L.dart_eq_dist_or_right_or_left e with h | h | h
              exacts [absurd h hd, Or.inl h, Or.inr h]), rfl, rfl⟩)
    · change S.EdgeKind s(Sum.inr (e, 2), Sum.inr (e, 3))
        (openSegment ℝ (S.zBridge e 2) (S.zBridge e 3))
      by_cases htr : S.L.isTreeDart e
      · rcases S.L.isChildDart_or_isParentDart htr with hch | hp
        · refine Or.inr (Or.inr (Or.inl ⟨e, 2, ⟨hch, Or.inr (Or.inr ⟨rfl, rfl⟩), fun z hz ↦ ?_⟩⟩))
          rw [S.zBridge_two_child hch, S.zBridge_three_child hch, openSegment_symm] at hz
          obtain ⟨y, rfl, h1, h2⟩ := hvert (S.dropYTop_child_bounds hch).1 z hz
          exact ⟨y, rfl, by linarith [S.L.radius_pos], h2, fun h ↦ absurd h (by decide),
            fun h ↦ absurd h (by decide), fun _ ↦ h1⟩
        · have hch : S.L.isChildDart e.symm := (S.L.isChildDart_symm_iff e).mpr hp
          have hne : e.fst ≠ S.L.root := fun h ↦ by
            have := ((S.L.isParentDart_iff e).mp hp).2; rw [h, TreeBoxLayout.depth_root] at this
            omega
          have h2 : S.zBridge e 2 = ⟨S.L.xCenter e.fst, S.L.yCenter e.fst + S.L.radius⟩ := by
            conv_lhs => rw [S.eq_distDart_of_isParentDart hp]
            rw [S.zBridge_two_dist e.fst, faceSign_of_ne_root S.L hne, one_mul]
          refine Or.inr (Or.inr (Or.inl
            ⟨e.symm, 0, ⟨hch, Or.inl ⟨rfl, by simp [Dart.symm_symm]⟩, fun z hz ↦ ?_⟩⟩))
          rw [h2, S.zBridge_three_parent hp] at hz
          obtain ⟨y, rfl, h1, h2'⟩ := hvert (by linarith [S.L.radius_pos]) z hz
          have hb : S.L.yCenter e.fst + 3 * S.L.radius < S.dropYTop e.symm :=
            (S.dropYTop_child_bounds hch).1
          exact ⟨y, rfl, h1, by linarith [S.L.radius_pos],
            fun _ ↦ h2', fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, htr, rfl,
          by rw [S.zBridge_two_port htr, S.zBridge_three_port htr, openSegment_symm]⟩)))
  rw [dualSubGraph_def] at hadj
  rcases a with u | ⟨e₁, i₁⟩ <;> rcases b with v | ⟨e₂, i₂⟩
  · exact False.elim hadj
  · rcases hadj with ⟨rfl, hi⟩; obtain rfl : i₂ = 0 := Fin.ext hi; exact hmk0 e₂
  · rcases hadj with ⟨rfl, hi⟩; obtain rfl : i₁ = 0 := Fin.ext hi
    rw [Sym2.eq_swap, openSegment_symm]; exact hmk0 e₁
  · rcases hadj with ⟨rfl, h1 | h2⟩ | ⟨h1, h2, rfl⟩
    · have hi : i₁.1 < 3 := by omega
      rw [show i₁ = (⟨i₁.1, hi⟩ : Fin 3).castSucc from Fin.ext rfl,
        show i₂ = (⟨i₁.1, hi⟩ : Fin 3).succ from Fin.ext (by simp [h1])]
      exact hmk_step e₁ ⟨i₁.1, hi⟩
    · have hi : i₂.1 < 3 := by omega
      rw [Sym2.eq_swap, openSegment_symm,
        show i₂ = (⟨i₂.1, hi⟩ : Fin 3).castSucc from Fin.ext rfl,
        show i₁ = (⟨i₂.1, hi⟩ : Fin 3).succ from Fin.ext (by simp [h2])]
      exact hmk_step e₁ ⟨i₂.1, hi⟩
    · obtain rfl : i₁ = 3 := Fin.ext h1; obtain rfl : i₂ = 3 := Fin.ext h2; simp only [pos]
      by_cases htr : S.L.isTreeDart e₁
      · have hmid : ∀ d : Φ.dualGraph.Dart, S.L.isChildDart d →
            S.EdgeKind s(Sum.inr (d.symm, 3), Sum.inr (d, 3))
              (openSegment ℝ (S.zBridge d.symm 3) (S.zBridge d 3)) := fun d hch ↦ by
          refine Or.inr (Or.inr (Or.inl ⟨d, 1, ⟨hch, Or.inr (Or.inl ⟨rfl, rfl⟩), fun z hz ↦ ?_⟩⟩))
          have h3p : S.zBridge d.symm 3 =
              ⟨S.L.xCenter d.snd, S.L.yCenter d.snd + 2 * S.L.radius⟩ :=
            S.zBridge_three_parent ((S.L.isParentDart_symm_iff d).mpr hch)
          rw [h3p, S.zBridge_three_child hch] at hz
          obtain ⟨y, rfl, h1', h2'⟩ := hvert (by linarith [S.L.radius_pos]) z hz
          exact ⟨y, rfl, by linarith [S.L.radius_pos],
            lt_trans h2' (S.dropYTop_child_bounds hch).1,
            fun h ↦ absurd h (by decide), fun _ ↦ ⟨h1', h2'⟩, fun h ↦ absurd h (by decide)⟩
        rcases S.L.isChildDart_or_isParentDart htr with hch | hp
        · rw [Sym2.eq_swap, openSegment_symm]; exact hmid e₁ hch
        · simpa [Dart.symm_symm] using hmid e₁.symm ((S.L.isChildDart_symm_iff e₁).mpr hp)
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e₁, htr, rfl, by rw [S.zBridge_three_port htr,
          S.zBridge_three_port ((S.L.isTreeDart_symm e₁).not.mpr htr), S.L.archY_symm]⟩)))
private lemma edgeKind_disjoint {ed₁ ed₂ : Sym2 (Φ.Face ⊕ (Φ.dualGraph.Dart × Fin 4))}
    {s₁ s₂ : Set ℂ} (h₁ : S.EdgeKind ed₁ s₁) (h₂ : S.EdgeKind ed₂ s₂) (hne : ed₁ ≠ ed₂) :
    Disjoint s₁ s₂ := by
  have hvP : ∀ {q : Φ.dualGraph.Dart} {z : ℂ}, ¬ S.L.isTreeDart q →
      z ∈ openSegment ℝ (⟨S.L.xSlot q, S.L.archY q⟩ : ℂ) ⟨S.L.xSlot q, S.dropYTop q⟩ →
      z = ⟨S.L.xSlot q, z.im⟩ ∧ S.L.archY q < z.im ∧ z.im < S.dropYTop q := fun {q z} hq hz ↦
    ⟨Complex.ext (openSegment_re_eq (a := (⟨S.L.xSlot q, S.L.archY q⟩ : ℂ))
      (b := ⟨S.L.xSlot q, S.dropYTop q⟩) rfl hz) rfl,
      openSegment_im_mem_Ioo (S.dropYTop_port_bounds hq).1 hz⟩
  have hAI : ∀ {a : Φ.dualGraph.Dart} {z : ℂ},
      z ∈ openSegment ℝ (⟨S.L.xSlot a, S.L.archY a⟩ : ℂ) ⟨S.L.xSlot a.symm, S.L.archY a⟩ →
      z.im = S.L.archY a := fun {a z} hz ↦
    openSegment_im_eq (a := (⟨S.L.xSlot a, S.L.archY a⟩ : ℂ))
      (b := ⟨S.L.xSlot a.symm, S.L.archY a⟩) rfl hz
  have h_ib : ∀ {ed₁ ed₂ s₁ s₂ u₁ e₁} {k₁ : Fin 3}, S.InBoxEdge ed₁ s₁ u₁ e₁ k₁ →
      S.EdgeKind ed₂ s₂ → ed₁ ≠ ed₂ → Disjoint s₁ s₂ := by
    rintro ed₁ ed₂ s₁ s₂ u₁ e₁ k₁ ⟨hf₁, hed₁, hpt₁⟩ h₂ hne
    have hbox1 : ∀ z ∈ s₁, z ∈ S.L.closedBox u₁ := fun z hz ↦ by
      obtain ⟨t, ht0, htR, rfl, _⟩ := hpt₁ z hz; exact S.ray_mem_closedBox ht0.le htR.le
    refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
    rcases h₂ with ⟨u₂, e₂, k₂, hf₂, hed₂, hpt₂⟩ | ⟨u₂, e₂, he₂, _, hs₂⟩ |
        ⟨d₂, _, hd₂, _, hpt₂⟩ | ⟨q₂, hq₂, _, hs₂⟩ | ⟨a₂, _, _, hs₂⟩
    · obtain ⟨t₁, ht10, _, hze1, hk10, hk11, hk12⟩ := hpt₁ z hz1
      obtain ⟨t₂, ht20, ht2R, hze2, hk20, hk21, hk22⟩ := hpt₂ z hz2
      obtain rfl := S.box_eq_of_mem (hbox1 z hz1) (hze2 ▸ S.ray_mem_closedBox ht20.le ht2R.le)
      obtain ⟨rfl, rfl⟩ := S.ray_dir_inj hf₁ hf₂ ht10 ht20 (hze1.symm.trans hze2)
      have h0 := S.norm_zBridge_zero e₁; rw [hf₁] at h0
      rcases hed₁ with ⟨rfl, hed₁⟩ | ⟨rfl, hed₁⟩ | ⟨rfl, _, hed₁⟩ <;>
        rcases hed₂ with ⟨rfl, hed₂⟩ | ⟨rfl, hed₂⟩ | ⟨rfl, _, hed₂⟩
      · exact hne (hed₁.trans hed₂.symm)
      · linarith [hk10 rfl, (hk21 rfl).1]
      · linarith [hk10 rfl, (hk22 rfl).2, S.R_tri_lt_R_ring]
      · linarith [(hk11 rfl).1, hk20 rfl]
      · exact hne (hed₁.trans hed₂.symm)
      · linarith [(hk11 rfl).2, (hk22 rfl).2]
      · linarith [(hk12 rfl).2, hk20 rfl, S.R_tri_lt_R_ring]
      · linarith [(hk12 rfl).2, (hk21 rfl).2]
      · exact hne (hed₁.trans hed₂.symm)
    · rw [hs₂] at hz2
      by_cases huv : u₁ = u₂
      · subst huv; obtain ⟨t, ht0, _, rfl, hk0, hk1, hk2⟩ := hpt₁ _ hz1
        have hb := S.horiz_bounds he₂ hz2; have h0 := S.norm_zBridge_zero e₁; rw [hf₁] at h0
        fin_cases k₁
        · rw [S.norm_ray_sub ht0.le] at hb; linarith [hk0 rfl, S.R_tri_lt_R_ring]
        · rw [S.norm_ray_sub ht0.le] at hb; linarith [(hk1 rfl).2]
        · have hre := (S.ray_re_sign (u := u₁) (e := e₁) ht0).1 (hk2 rfl).1
          rcases he₂ with rfl | rfl
          · linarith [(hb.2.2.1 rfl).1, (hb.2.2.1 rfl).2.1]
          · linarith [(hb.2.2.2 rfl).2.1, (hb.2.2.2 rfl).2.2]
      · exact S.horiz_notMem_closedBox_of_ne he₂ (Ne.symm huv) hz2 (hbox1 z hz1)
    · obtain ⟨y, rfl, hlo, hhi, _⟩ := hpt₂ z hz2
      have hb := S.dropYTop_child_bounds hd₂
      exact S.vTree_point_notMem_closedBox hd₂ hlo (hhi.trans hb.2.1)
        (fun h ↦ by linarith [hb.2.2 h]) u₁ (hbox1 _ hz1)
    · obtain ⟨hzeq, _, hhi⟩ := hvP hq₂ (hs₂ ▸ hz2)
      exact S.vPort_point_notMem_closedBox
        (fun h ↦ by linarith [(S.dropYTop_port_bounds hq₂).2.2 h]) u₁ (hzeq ▸ hbox1 z hz1)
    · exact S.archY_notMem_closedBox a₂ (hAI (hs₂ ▸ hz2)) (hbox1 z hz1)
  have h_hz : ∀ {ed₁ ed₂ s₁ s₂ u₁ e₁}, (e₁ = S.L.rightDart u₁ ∨ e₁ = S.L.leftDart u₁) →
      ed₁ = s(Sum.inr (e₁, 1), Sum.inr (e₁, 2)) →
      s₁ = openSegment ℝ (S.zBridge e₁ 1) (S.zBridge e₁ 2) →
      S.EdgeKind ed₂ s₂ → ed₁ ≠ ed₂ → Disjoint s₁ s₂ := fun he₁ hed₁ hs₁ h₂ hne ↦ by
    rcases h₂ with ⟨u₂, e₂, k₂, h2⟩ | ⟨u₂, e₂, he₂, hed₂, hs₂⟩ |
        ⟨d₂, _, hd₂, _, hpt₂⟩ | ⟨q₂, hq₂, _, hs₂⟩ | ⟨a₂, _, _, hs₂⟩
    · exact (h_ib h2 (Or.inr (Or.inl ⟨_, _, he₁, hed₁, hs₁⟩)) hne.symm).symm
    · rw [hs₁, hs₂]; exact S.horiz_disjoint he₁ he₂ (fun h ↦ hne (by rw [hed₁, hed₂, h]))
    · refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
      obtain ⟨y, rfl, hlo, hhi, _⟩ := hpt₂ z hz2
      exact S.vTree_point_notMem_horiz he₁ hd₂ hlo
        (hhi.trans (S.dropYTop_child_bounds hd₂).2.1) (hs₁ ▸ hz1)
    · refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
      obtain ⟨hzeq, _, hhi⟩ := hvP hq₂ (hs₂ ▸ hz2)
      exact S.vPort_point_notMem_horiz he₁ hq₂
        (hhi.trans (S.dropYTop_port_bounds hq₂).2.1) (hzeq ▸ hs₁ ▸ hz1)
    · exact Set.disjoint_left.mpr fun z hz1 hz2 ↦
        S.archY_notMem_horiz he₁ a₂ (hAI (hs₂ ▸ hz2)) (hs₁ ▸ hz1)
  have h_vt : ∀ {ed₁ ed₂ s₁ s₂ d₁} {k₁ : Fin 3}, S.VTreeEdge ed₁ s₁ d₁ k₁ →
      S.EdgeKind ed₂ s₂ → ed₁ ≠ ed₂ → Disjoint s₁ s₂ := fun {ed₁ _ _ _ d₁ k₁} h1 h₂ hne ↦ by
    rcases h₂ with ⟨u₂, e₂, k₂, h2⟩ | ⟨u₂, e₂, he₂, hed₂, hs₂⟩ |
        ⟨d₂, k₂, hd₂, hed₂, hpt₂⟩ | ⟨q₂, hq₂, _, hs₂⟩ | ⟨a₂, _, _, hs₂⟩
    · exact (h_ib h2 (Or.inr (Or.inr (Or.inl ⟨d₁, k₁, h1⟩))) hne.symm).symm
    · exact (h_hz he₂ hed₂ hs₂ (Or.inr (Or.inr (Or.inl ⟨d₁, k₁, h1⟩))) hne.symm).symm
    · rcases h1 with ⟨hd₁, hed₁, hpt₁⟩
      refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
      obtain ⟨y₁, hze1, _, _, hk10, hk11, hk12⟩ := hpt₁ z hz1
      obtain ⟨y₂, hze2, _, _, hk20, hk21, hk22⟩ := hpt₂ z hz2
      obtain ⟨rfl, rfl⟩ := S.vTree_pt_eq hd₁ hd₂ (hze1.symm.trans hze2)
      fin_cases k₁ <;> fin_cases k₂ <;> simp at hed₁ hed₂ hk10 hk11 hk12 hk20 hk21 hk22 <;>
        first | exact hne (hed₁.trans hed₂.symm) | linarith [S.L.radius_pos]
    · refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
      obtain ⟨y, hze1, _⟩ := h1.2.2 z hz1; obtain ⟨hze2, _⟩ := hvP hq₂ (hs₂ ▸ hz2)
      exact S.xCenter_ne_xSlot (S.child_snd_ne_root h1.1) q₂
        (congrArg Complex.re (hze1.symm.trans hze2))
    · refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
      obtain ⟨y, hze1, hlo, _⟩ := h1.2.2 z hz1
      have him : y = S.L.archY a₂ := by rw [← hAI (hs₂ ▸ hz2), hze1]
      linarith [S.L.archY_lt_yCenter_sub a₂ d₁.snd, S.L.radius_pos]
  have h_vp : ∀ {ed₁ ed₂ s₁ s₂ q₁}, ¬ S.L.isTreeDart q₁ →
      ed₁ = s(Sum.inr (q₁, 2), Sum.inr (q₁, 3)) →
      s₁ = openSegment ℝ (⟨S.L.xSlot q₁, S.L.archY q₁⟩ : ℂ) ⟨S.L.xSlot q₁, S.dropYTop q₁⟩ →
      S.EdgeKind ed₂ s₂ → ed₁ ≠ ed₂ → Disjoint s₁ s₂ := fun hq₁ hed₁ hs₁ h₂ hne ↦ by
    rcases h₂ with ⟨u₂, e₂, k₂, h2⟩ | ⟨u₂, e₂, he₂, hed₂, hs₂⟩ |
        ⟨d₂, k₂, h2⟩ | ⟨_, _, hed₂, hs₂⟩ | ⟨_, ha₂, _, hs₂⟩
    · exact (h_ib h2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hq₁, hed₁, hs₁⟩)))) hne.symm).symm
    · exact (h_hz he₂ hed₂ hs₂
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hq₁, hed₁, hs₁⟩)))) hne.symm).symm
    · exact (h_vt h2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hq₁, hed₁, hs₁⟩)))) hne.symm).symm
    · rw [hs₁, hs₂]; exact openSegment_disjoint_of_re_eq_ne rfl rfl
        (S.xSlot_ne_of_ne fun h ↦ hne (by rw [hed₁, hed₂, h]))
    · rw [hs₁, hs₂]; exact S.L.port_drop_arch_disjoint ha₂ hq₁ (S.dropYTop_port_bounds hq₁).1.le
  rcases h₁ with ⟨u₁, e₁, k₁, h1⟩ | ⟨u₁, e₁, he₁, hed₁, hs₁⟩ |
      ⟨d₁, k₁, h1⟩ | ⟨q₁, hq₁, hed₁, hs₁⟩ | ⟨a₁, ha₁, hed₁, hs₁⟩
  · exact h_ib h1 h₂ hne
  · exact h_hz he₁ hed₁ hs₁ h₂ hne
  · exact h_vt h1 h₂ hne
  · exact h_vp hq₁ hed₁ hs₁ h₂ hne
  · rcases h₂ with ⟨u₂, e₂, k₂, h2⟩ | ⟨u₂, e₂, he₂, hed₂, hs₂⟩ |
        ⟨d₂, k₂, h2⟩ | ⟨q₂, hq₂, hed₂, hs₂⟩ | ⟨a₂, ha₂, hed₂, hs₂⟩
    · exact (h_ib h2 (Or.inr (Or.inr (Or.inr (Or.inr ⟨a₁, ha₁, hed₁, hs₁⟩)))) hne.symm).symm
    · exact (h_hz he₂ hed₂ hs₂
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨a₁, ha₁, hed₁, hs₁⟩)))) hne.symm).symm
    · exact (h_vt h2 (Or.inr (Or.inr (Or.inr (Or.inr ⟨a₁, ha₁, hed₁, hs₁⟩)))) hne.symm).symm
    · exact (h_vp hq₂ hed₂ hs₂
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨a₁, ha₁, hed₁, hs₁⟩)))) hne.symm).symm
    · have hne_e : a₁.edge ≠ a₂.edge := fun h ↦ hne <| by
        rw [hed₁, hed₂]
        rcases Sym2.eq_iff.mp h with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [(Dart.ext _ _ (Prod.ext e1 e2) : a₁ = a₂)]
        · rw [(Dart.ext _ _ (Prod.ext e1 e2) : a₁ = a₂.symm), Dart.symm_symm, Sym2.eq_swap]
      rw [hs₁, hs₂]; exact S.L.port_arch_disjoint ha₁ ha₂ hne_e
private lemma vert_notMem_edge {a b w : Φ.Face ⊕ (Φ.dualGraph.Dart × Fin 4)}
    (hadj : (dualSubGraph Φ 3).Adj a b) : S.pos w ∉ openSegment ℝ (S.pos a) (S.pos b) := by
  intro hmem; have hv := S.vert_classify w; have he := S.edge_classify hadj
  rcases he with ⟨u, e, k, hf, _, hpt⟩ | ⟨u, e, he, _, hs⟩ | ⟨d, k, hd, _, hpt⟩ |
      ⟨q, hq, _, hs⟩ | ⟨a, ha, _, hs⟩
  · obtain ⟨t, ht0, htR, hze, hk0, hk1, hk2⟩ := hpt (S.pos w) hmem
    have hbox : S.pos w ∈ S.L.closedBox u := hze ▸ S.ray_mem_closedBox ht0.le htR.le
    rcases hv with ⟨u', r, _, _, hbox', hn', hs'⟩ | ⟨d, _, hd, hp, hlo, hhi, hrt, _⟩ |
        ⟨_, _, hnd, _, hp⟩ | ⟨q, _, _, hp⟩
    · obtain rfl := S.box_eq_of_mem hbox hbox'
      obtain rfl : r = t := by rw [← hn', hze, S.norm_ray_sub ht0.le]
      rcases hs' with ⟨_, h0⟩ | ⟨e', hf', ⟨rfl, hp', hlt', hq'⟩ | ⟨_, rfl, hq'⟩ | ⟨_, _, rfl, _⟩⟩
      · linarith
      · obtain ⟨rfl, _⟩ := S.ray_dir_inj hf hf' ht0 hp' (hze.symm.trans hq')
        have hn0 : ‖S.zBridge e 0 - S.iso.zFace u‖ = r := by
          rw [show S.zBridge e 0 = S.pos (Sum.inr (e, 0)) from rfl, hq', S.norm_ray_sub hp'.le]
        fin_cases k <;> simp at hk0 hk1 hk2 <;> linarith [S.R_tri_lt_R_ring]
      · obtain ⟨rfl, _⟩ := S.ray_dir_inj hf hf' ht0 S.R_ring_pos (hze.symm.trans hq')
        have h0 := S.norm_zBridge_zero e; rw [hf] at h0
        fin_cases k <;> simp at hk0 hk1 hk2; linarith [S.R_tri_lt_R_ring]
      · linarith
    · exact S.vTree_point_notMem_closedBox hd hlo hhi hrt u (hp ▸ hbox)
    · exact S.vPort_point_notMem_closedBox (fun h ↦ absurd h hnd) u (hp ▸ hbox)
    · exact S.archY_notMem_closedBox q (by rw [hp]) hbox
  · rw [hs] at hmem
    rcases hv with ⟨u', _, _, _, hbox', hn', hs'⟩ | ⟨d, _, hd, hp, hlo, hhi, _, _⟩ |
        ⟨q, hq, _, _, hp⟩ | ⟨q, _, _, hp⟩
    · by_cases hu : u = u'
      · subst hu; have hb := S.horiz_bounds he hmem
        rcases hs' with ⟨_, rfl⟩ | ⟨e', _, ⟨_, _, hlt, _⟩ | ⟨_, rfl, _⟩ | ⟨_, hd', rfl, hq'⟩⟩
        · linarith [S.R_ring_pos]
        · linarith [S.R_tri_lt_R_ring]
        · linarith
        · have hre := (S.ray_re_sign (u := u) (e := e') S.L.radius_pos).1 hd'; rw [← hq'] at hre
          rcases he with rfl | rfl
          · linarith [(hb.2.2.1 rfl).1, (hb.2.2.1 rfl).2.1]
          · linarith [(hb.2.2.2 rfl).2.1, (hb.2.2.2 rfl).2.2]
      · exact S.horiz_notMem_closedBox_of_ne he hu hmem hbox'
    · exact S.vTree_point_notMem_horiz he hd hlo hhi (hp ▸ hmem)
    · exact S.vPort_point_notMem_horiz he hq (S.dropYTop_port_bounds hq).2.1 (hp ▸ hmem)
    · exact S.archY_notMem_horiz he q (by rw [hp]) hmem
  · obtain ⟨y, hze, hlo, hhi, hk0, hk1, hk2⟩ := hpt (S.pos w) hmem
    rcases hv with ⟨u, _, _, _, hbox, _, _⟩ | ⟨d', y', hd', hp', _, _, _, hs'⟩ |
        ⟨q, _, _, _, hp⟩ | ⟨q, _, _, hp⟩
    · have hb := S.dropYTop_child_bounds hd
      exact S.vTree_point_notMem_closedBox hd hlo (hhi.trans hb.2.1)
        (fun h ↦ by linarith [hb.2.2 h]) u (hze ▸ hbox)
    · obtain ⟨rfl, rfl⟩ := S.vTree_pt_eq hd hd' (hze.symm.trans hp')
      fin_cases k <;> simp at hk0 hk1 hk2 <;>
        rcases hs' with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ <;> linarith [S.L.radius_pos]
    · exact S.xCenter_ne_xSlot (S.child_snd_ne_root hd) q
        (congrArg Complex.re (hze.symm.trans hp))
    · exact S.xCenter_ne_xSlot (S.child_snd_ne_root hd) q
        (congrArg Complex.re (hze.symm.trans hp))
  · rw [hs] at hmem
    have hze : S.pos w = ⟨S.L.xSlot q, (S.pos w).im⟩ := Complex.ext (openSegment_re_eq
      (a := (⟨S.L.xSlot q, S.L.archY q⟩ : ℂ)) (b := ⟨S.L.xSlot q, S.dropYTop q⟩) rfl hmem) rfl
    have him := openSegment_im_mem_Ioo (S.dropYTop_port_bounds hq).1 hmem
    rcases hv with ⟨u, _, _, _, hbox, _, _⟩ | ⟨d, _, hd, hp, _, _, _, _⟩ |
        ⟨q', _, _, _, hp⟩ | ⟨q', _, _, hp⟩
    · exact S.vPort_point_notMem_closedBox
        (fun h ↦ by linarith [(S.dropYTop_port_bounds hq).2.2 h]) u (hze ▸ hbox)
    · exact S.xCenter_ne_xSlot (S.child_snd_ne_root hd) q
        (congrArg Complex.re (hp.symm.trans hze))
    · obtain ⟨rfl, _⟩ := S.vPort_pt_eq (hze.symm.trans hp); linarith [him.2]
    · obtain ⟨rfl, _⟩ := S.vPort_pt_eq (hze.symm.trans hp); linarith [him.1]
  · rw [hs] at hmem
    have him : (S.pos w).im = S.L.archY a := openSegment_im_eq
      (a := (⟨S.L.xSlot a, S.L.archY a⟩ : ℂ)) (b := ⟨S.L.xSlot a.symm, S.L.archY a⟩) rfl hmem
    rcases hv with ⟨u, _, _, _, hbox, _, _⟩ | ⟨d, y, _, hp, hlo, _, _, _⟩ |
        ⟨q, hq, _, _, hp⟩ | ⟨q, hq, _, hp⟩
    · exact S.archY_notMem_closedBox a him hbox
    · have : (S.pos w).im = y := by rw [hp]
      linarith [S.L.archY_lt_yCenter_sub a d.snd, S.L.radius_pos]
    · have hdrop : (S.pos w).im = S.dropYTop q := by rw [hp]
      have hnp : ¬ S.L.isParentDart q := fun h ↦ hq ((S.L.isParentDart_iff q).mp h).1
      linarith [S.L.archY_lt_yCenter_sub a q.fst, (S.dropYTop_bounds_of_not_parent hnp).1]
    · exact S.L.port_point_notMem_arch ha hq le_rfl (hp ▸ hmem)
private lemma isStraightLinePlanar : (dualSubGraph Φ 3).IsStraightLinePlanarEmbedding S.pos := by
  rw [SimpleGraph.isStraightLinePlanarEmbedding_iff]
  exact ⟨S.pos_injective, fun _ _ _ _ h1 h2 hne ↦
    S.edgeKind_disjoint (S.edge_classify h1) (S.edge_classify h2) hne,
    fun _ _ _ h _ _ ↦ S.vert_notMem_edge h⟩
end Routing
end RoutingSetup

/-! ### 3. Public existence theorems for subdivided planar decompositions -/

public section

/-- **Existence of a `k = 3` subdivided planar decomposition**: every oriented immersion `(x, n)`
of a consistently oriented simple-dual planar triangulation `Φ` admits a `k = 3` subdivided planar
decomposition. -/
theorem exists_subdividedPlanarDecomposition_k3 {V : Type u} {G : SimpleGraph V}
    (Φ : G.SurfaceEmbedding.{u, w}) (htri : Φ.IsTriangulation)
    (ho : Φ.IsConsistentOrientation) (hχ : Φ.eulerChar = 2) (hsd : Φ.IsSimpleDual)
    {x : V → Fin 3 → ℝ} {n : Φ.Face → Fin 3 → ℝ}
    (hori : IsOrientedImmersion Φ htri ho x n) :
    Nonempty (SubdividedPlanarDecomposition Φ htri ho hsd x n 3) := by
  obtain ⟨T, hTle, hTacyc, hTreach⟩ := exists_spanningAcyclic_le G
  have hstr : Φ.IsStrong := (Φ.isTriangulation_iff.mp htri).1
  obtain ⟨u₀⟩ :=
    (Φ.dualComplSpanningTree_isTree hstr ho hχ hsd hTle hTacyc hTreach).connected.nonempty
  have hdeg : Φ.sides u₀ = 3 := (Φ.isTriangulation_iff.mp htri).2 u₀
  let c₀ : Φ.toSurfaceModel.Corner := ⟨u₀, ⟨0, by change 0 < Φ.sides u₀; omega⟩⟩
  let e₀ : Φ.dualGraph.Dart := (Φ.dualDartEquiv hstr ho hsd).symm ((Φ.cornerDartEquiv ho) c₀)
  let _ : Finite Φ.Face := Φ.finite_face
  let S_fin : Finset Φ.toSurfaceModel.Corner := Set.finite_univ.toFinset
  have hc₀ : c₀ ∈ S_fin := by simp [S_fin]
  let R_tri : ℝ := 1 + S_fin.sup' ⟨c₀, hc₀⟩ (cornerDist3D Φ htri x)
  have hR_pos : 0 < R_tri := by
    have h0 : 0 ≤ cornerDist3D Φ htri x c₀ := Real.sqrt_nonneg _
    linarith [Finset.le_sup' (cornerDist3D Φ htri x) hc₀]
  have hR_tri : ∀ c, cornerDist3D Φ htri x c < R_tri := fun c ↦ by
    linarith [Finset.le_sup' (cornerDist3D Φ htri x) (show c ∈ S_fin by simp [S_fin])]
  let L : TreeBoxLayout Φ htri ho hχ hsd :=
    ⟨T, hTle, hTacyc, hTreach, e₀, R_tri + 2, by linarith, -1, by norm_num⟩
  let S : RoutingSetup Φ htri ho hχ hsd x n := ⟨hori, L, rfl, R_tri, hR_pos, rfl, hR_tri⟩
  exact ⟨⟨S.iso, S.zBridge, fun _ ↦ rfl, by
    convert S.isStraightLinePlanar using 1; funext v; rcases v with u | ⟨e, i⟩ <;> rfl⟩⟩

/-- **Existence of a subdivided planar decomposition**: every oriented immersion `(x, n)` of a
consistently oriented simple-dual planar triangulation `Φ` admits a subdivided planar
decomposition of some subdivision order `k : ℕ`. -/
theorem exists_subdividedPlanarDecomposition {V : Type u} {G : SimpleGraph V}
    (Φ : G.SurfaceEmbedding.{u, w}) (htri : Φ.IsTriangulation)
    (ho : Φ.IsConsistentOrientation) (hχ : Φ.eulerChar = 2) (hsd : Φ.IsSimpleDual)
    {x : V → Fin 3 → ℝ} {n : Φ.Face → Fin 3 → ℝ}
    (hori : IsOrientedImmersion Φ htri ho x n) :
    ∃ k : ℕ, Nonempty (SubdividedPlanarDecomposition Φ htri ho hsd x n k) :=
  ⟨3, exists_subdividedPlanarDecomposition_k3 Φ htri ho hχ hsd hori⟩

end

end Papers.arxiv_2409_19639

