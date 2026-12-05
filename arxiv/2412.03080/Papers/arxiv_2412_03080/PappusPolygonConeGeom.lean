module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yunhi Cho and Hyounggyu Choi, "Uniqueness of non-Euclidean Mass Center System and Generalized
Pappus' Centroid Theorems in Three Geometries", arXiv:2412.03080 (v1),
https://arxiv.org/abs/2412.03080. Original paper copyright (c) 2024 Yunhi Cho and Hyounggyu Choi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2412_03080/README.md.
-/

public import Papers.arxiv_2412_03080.PappusConeLeaf
public import Papers.arxiv_2412_03080.RegularPolygon

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Geometry of Non-Euclidean Right Regular-Polygon Cones (Subsection 5.4.4)

Intrinsic right regular $n$-gonal cones `rightPolygonCone G hG n a h` for non-Euclidean
geometries ($G \neq \mathrm{.euclidean}$) along `coneAxisCurve G 2`, slice apothem and side-length
bounds (`conePolygonSliceApothem`, `conePolygonSliceSide`), ambient closed-ball containment and
unit-density integrability, and all four geodesic right triangles
$\triangle OAC, \triangle OA'C', \triangle ABC, \triangle A'B'C'$ from `pyramid.pdf_tex`.

## Main declarations

* `Papers.arxiv_2412_03080.conePolygonApothem`,
  `Papers.arxiv_2412_03080.conePolygonSliceApothem`,
  `Papers.arxiv_2412_03080.conePolygonSliceSide`,
  `Papers.arxiv_2412_03080.conePolygonSlice`,
  `Papers.arxiv_2412_03080.rightPolygonCone`,
  `Papers.arxiv_2412_03080.rightPolygonCone_subset_closedBall`,
  `Papers.arxiv_2412_03080.isBounded_rightPolygonCone`,
  `Papers.arxiv_2412_03080.integrableOn_one_rightPolygonCone`:
  slice parameters, intrinsic right $n$-gonal cone, boundedness, and unit-density integrability.
* `Papers.arxiv_2412_03080.conePolygonSliceSide_bounds_spherical`,
  `Papers.arxiv_2412_03080.conePolygonSliceSide_bounds_hyperbolic`:
  bounds and apothem-side trigonometric/hyperbolic identities for cross-sectional slices.
* `Papers.arxiv_2412_03080.rightPolygonCone_triangle_laws_spherical`,
  `Papers.arxiv_2412_03080.rightPolygonCone_triangle_laws_hyperbolic`:
  all four geodesic right-triangle laws (`\label{triangle}`, `pyramid.pdf_tex`) in
  `rightPolygonCone`.

## Source correspondence

* `Mass_Center_and_Pappus.tex`, `arXiv:2412.03080v1`,
  Subsection 5.4.4 (`\label{cone2}`, lines 2391–2428) and `pyramid.pdf_tex`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2412_03080

open Bornology Filter Function Matrix MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Slice Parameters, Intrinsic Right Polygon Cone, and Integrability -/

/-- Base apothem $b$ of a regular $n$-gon of side length $a$ in geometry `G`. -/
def conePolygonApothem (G : GeometryKind) (n : ℕ) (a : ℝ) : ℝ :=
  regularPolygonApothem G n a

theorem conePolygonApothem_def (G : GeometryKind) (n : ℕ) (a : ℝ) :
    conePolygonApothem G n a = regularPolygonApothem G n a := by rfl

@[simp, grind =] theorem conePolygonApothem_spherical (n : ℕ) (a : ℝ) :
    conePolygonApothem .spherical n a = sphApothem n a := by
  simp [conePolygonApothem_def]

@[simp, grind =] theorem conePolygonApothem_hyperbolic (n : ℕ) (a : ℝ) :
    conePolygonApothem .hyperbolic n a = hypApothem n a := by
  simp [conePolygonApothem_def]

/-- Slice apothem $\alpha(t)$ at height $t$ of a right regular $n$-gonal cone with base side
length $a$ and height $h$. -/
def conePolygonSliceApothem (G : GeometryKind) (n : ℕ) (a h t : ℝ) : ℝ :=
  coneSliceRadius G (conePolygonApothem G n a) h t

theorem conePolygonSliceApothem_def (G : GeometryKind) (n : ℕ) (a h t : ℝ) :
    conePolygonSliceApothem G n a h t = coneSliceRadius G (conePolygonApothem G n a) h t := by rfl

@[simp, grind =] theorem conePolygonSliceApothem_spherical (n : ℕ) (a h t : ℝ) :
    conePolygonSliceApothem .spherical n a h t = coneSliceRadius .spherical (sphApothem n a) h t :=
  by simp [conePolygonSliceApothem_def]

@[simp, grind =] theorem conePolygonSliceApothem_hyperbolic (n : ℕ) (a h t : ℝ) :
    conePolygonSliceApothem .hyperbolic n a h t =
      coneSliceRadius .hyperbolic (hypApothem n a) h t := by
  simp [conePolygonSliceApothem_def]

/-- Slice side length $\gamma(t)$ at height $t$ of a right regular $n$-gonal cone with base side
length $a$ and height $h$, satisfying $\tan_X(\gamma(t)/2) = \tan(\pi/n)\sin_X(\alpha(t))$. -/
def conePolygonSliceSide (G : GeometryKind) (n : ℕ) (a h t : ℝ) : ℝ :=
  match G with
  | .euclidean => a / h * t
  | .spherical => 2 * Real.arctan
      (Real.tan (Real.pi / n) * Real.sin (conePolygonSliceApothem .spherical n a h t))
  | .hyperbolic => 2 * Real.artanh
      (Real.tan (Real.pi / n) * Real.sinh (conePolygonSliceApothem .hyperbolic n a h t))

theorem conePolygonSliceSide_def (G : GeometryKind) (n : ℕ) (a h t : ℝ) :
    conePolygonSliceSide G n a h t =
      match G with
      | .euclidean => a / h * t
      | .spherical => 2 * Real.arctan
          (Real.tan (Real.pi / n) * Real.sin (conePolygonSliceApothem .spherical n a h t))
      | .hyperbolic => 2 * Real.artanh
          (Real.tan (Real.pi / n) * Real.sinh (conePolygonSliceApothem .hyperbolic n a h t)) := by
  rfl

@[simp, grind =] theorem conePolygonSliceSide_spherical (n : ℕ) (a h t : ℝ) :
    conePolygonSliceSide .spherical n a h t = 2 * Real.arctan
      (Real.tan (Real.pi / n) * Real.sin (conePolygonSliceApothem .spherical n a h t)) := by rfl

@[simp, grind =] theorem conePolygonSliceSide_hyperbolic (n : ℕ) (a h t : ℝ) :
    conePolygonSliceSide .hyperbolic n a h t = 2 * Real.artanh
      (Real.tan (Real.pi / n) * Real.sinh (conePolygonSliceApothem .hyperbolic n a h t)) := by
  rfl

@[simp, grind =] theorem conePolygonSliceSide_zero (G : GeometryKind) (n : ℕ) (a h : ℝ) :
    conePolygonSliceSide G n a h 0 = 0 := by
  cases G <;> simp [conePolygonSliceSide_def, conePolygonSliceApothem_def]

theorem conePolygonSliceSide_self_spherical {n : ℕ} (hn : 3 ≤ n) {a h : ℝ} (ha0 : 0 < a)
    (ha : a < 2 * Real.pi / n) (hh0 : 0 < h) (hh_lt : h < Real.pi) :
    conePolygonSliceSide .spherical n a h h = a := by
  obtain ⟨hb0, hb_lt, _, htri, _⟩ := sphApothem_props hn ha0 ha
  have hθ := pi_div_mem_Ioo hn
  have hhalf_lt : a / 2 < Real.pi / 2 := (sph_params_bounds hn ha0 ha).2.1.trans hθ.2
  rw [conePolygonSliceSide_spherical, conePolygonSliceApothem_spherical,
    coneSliceRadius_self (fun _ ↦ ⟨by linarith [Real.pi_pos], hb_lt⟩)
      (fun _ ↦ ⟨hh0, hh_lt⟩) hh0.ne',
    ← htri, Real.arctan_tan (by linarith [Real.pi_pos]) hhalf_lt]
  ring

theorem conePolygonSliceSide_self_hyperbolic {n : ℕ} (hn : 3 ≤ n) {a h : ℝ} (ha0 : 0 < a)
    (hh0 : 0 < h) :
    conePolygonSliceSide .hyperbolic n a h h = a := by
  obtain ⟨_, _, htri, _, _⟩ := hypApothem_props hn ha0
  rw [conePolygonSliceSide_hyperbolic, conePolygonSliceApothem_hyperbolic,
    coneSliceRadius_self (fun hc ↦ by cases hc) (fun hc ↦ by cases hc) hh0.ne',
    ← htri, Real.artanh_tanh]
  ring

/-- Bounds and exact trigonometric apothem-side relations on a spherical cross-sectional slice. -/
theorem conePolygonSliceSide_bounds_spherical {n : ℕ} (hn : 3 ≤ n) {a h t : ℝ} (ha0 : 0 < a)
    (ha : a < 2 * Real.pi / n) (hh0 : 0 < h) (hh_le : h ≤ Real.pi / 2)
    (ht0 : 0 < t) (hth : t ≤ h) :
    let α := conePolygonSliceApothem .spherical n a h t
    let γ := conePolygonSliceSide .spherical n a h t
    0 < α ∧ α < Real.pi / 2 ∧ α ≤ sphApothem n a ∧
      0 < γ ∧ γ ≤ a ∧ γ < 2 * Real.pi / n ∧
      sphApothem n γ = α ∧
      Real.tan (γ / 2) = Real.tan (Real.pi / n) * Real.sin α := by
  dsimp only
  have hpi := Real.pi_pos
  have hθ := pi_div_mem_Ioo hn
  obtain ⟨hb0, hb_lt, _, htri, _⟩ := sphApothem_props hn ha0 ha
  have htθ_pos : 0 < Real.tan (Real.pi / n) := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
  have hhalf_lt : a / 2 < Real.pi / 2 := (sph_params_bounds hn ha0 ha).2.1.trans hθ.2
  have hα0 : 0 < conePolygonSliceApothem .spherical n a h t := by
    rw [conePolygonSliceApothem_spherical]
    exact coneSliceRadius_pos_of_pos hb0 (fun _ ↦ hb_lt) hh0 (fun _ ↦ by linarith [hh_le]) ht0 hth
  have hα_le : conePolygonSliceApothem .spherical n a h t ≤ sphApothem n a := by
    rw [conePolygonSliceApothem_spherical]
    exact coneSliceRadius_le hb0.le (fun _ ↦ hb_lt) hh0 (fun _ ↦ hh_le) ht0.le hth
  have hα_lt : conePolygonSliceApothem .spherical n a h t < Real.pi / 2 := hα_le.trans_lt hb_lt
  have hsin_pos : 0 < Real.sin (conePolygonSliceApothem .spherical n a h t) :=
    Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith)
  have hsin_le : Real.sin (conePolygonSliceApothem .spherical n a h t) ≤
      Real.sin (sphApothem n a) :=
    Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hα_le
  have harg_le : Real.tan (Real.pi / n) * Real.sin (conePolygonSliceApothem .spherical n a h t) ≤
      Real.tan (a / 2) := by
    rw [htri]; exact mul_le_mul_of_nonneg_left hsin_le htθ_pos.le
  have hγ0 : 0 < conePolygonSliceSide .spherical n a h t := by
    rw [conePolygonSliceSide_spherical]
    exact mul_pos two_pos (Real.arctan_pos.mpr (mul_pos htθ_pos hsin_pos))
  have hγ_le : conePolygonSliceSide .spherical n a h t ≤ a := by
    rw [conePolygonSliceSide_spherical]
    conv_rhs => rw [show a = 2 * (a / 2) by ring]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    exact (Real.arctan_mono harg_le).trans_eq (Real.arctan_tan (by linarith) hhalf_lt)
  have htan_γ : Real.tan (conePolygonSliceSide .spherical n a h t / 2) =
      Real.tan (Real.pi / n) * Real.sin (conePolygonSliceApothem .spherical n a h t) := by
    rw [conePolygonSliceSide_spherical,
      show 2 * Real.arctan _ / 2 = Real.arctan _ by ring, Real.tan_arctan]
  have hapo : sphApothem n (conePolygonSliceSide .spherical n a h t) =
      conePolygonSliceApothem .spherical n a h t := by
    rw [sphApothem_def, htan_γ, mul_div_cancel_left₀ _ htθ_pos.ne',
      Real.arcsin_sin (by linarith) hα_lt.le]
  exact ⟨hα0, hα_lt, hα_le, hγ0, hγ_le, hγ_le.trans_lt ha, hapo, htan_γ⟩

/-- Bounds and exact hyperbolic apothem-side relations on a hyperbolic cross-sectional slice. -/
theorem conePolygonSliceSide_bounds_hyperbolic {n : ℕ} (hn : 3 ≤ n) {a h t : ℝ} (ha0 : 0 < a)
    (hh0 : 0 < h) (ht0 : 0 < t) (hth : t ≤ h) :
    let α := conePolygonSliceApothem .hyperbolic n a h t
    let γ := conePolygonSliceSide .hyperbolic n a h t
    0 < α ∧ α ≤ hypApothem n a ∧
      0 < γ ∧ γ ≤ a ∧
      hypApothem n γ = α ∧
      Real.tanh (γ / 2) = Real.tan (Real.pi / n) * Real.sinh α := by
  dsimp only
  have hθ := pi_div_mem_Ioo hn
  obtain ⟨hb0, _, htri, _, _⟩ := hypApothem_props hn ha0
  have htθ_pos : 0 < Real.tan (Real.pi / n) := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
  have hα0 : 0 < conePolygonSliceApothem .hyperbolic n a h t := by
    rw [conePolygonSliceApothem_hyperbolic]
    exact coneSliceRadius_pos_of_pos hb0 (fun hc ↦ by cases hc) hh0 (fun hc ↦ by cases hc) ht0 hth
  have hα_le : conePolygonSliceApothem .hyperbolic n a h t ≤ hypApothem n a := by
    rw [conePolygonSliceApothem_hyperbolic]
    exact coneSliceRadius_le hb0.le (fun hc ↦ by cases hc) hh0 (fun hc ↦ by cases hc) ht0.le hth
  have hsh_pos : 0 < Real.sinh (conePolygonSliceApothem .hyperbolic n a h t) :=
    Real.sinh_pos_iff.mpr hα0
  have hsh_le : Real.sinh (conePolygonSliceApothem .hyperbolic n a h t) ≤
      Real.sinh (hypApothem n a) := Real.sinh_le_sinh.mpr hα_le
  have harg_le : Real.tan (Real.pi / n) *
      Real.sinh (conePolygonSliceApothem .hyperbolic n a h t) ≤ Real.tanh (a / 2) := by
    rw [htri]; exact mul_le_mul_of_nonneg_left hsh_le htθ_pos.le
  have harg_pos : 0 < Real.tan (Real.pi / n) *
      Real.sinh (conePolygonSliceApothem .hyperbolic n a h t) := mul_pos htθ_pos hsh_pos
  have harg_lt : Real.tan (Real.pi / n) *
      Real.sinh (conePolygonSliceApothem .hyperbolic n a h t) < 1 :=
    harg_le.trans_lt (Real.tanh_lt_one (a / 2))
  have hγ0 : 0 < conePolygonSliceSide .hyperbolic n a h t := by
    rw [conePolygonSliceSide_hyperbolic]
    exact mul_pos two_pos (Real.artanh_pos ⟨harg_pos, harg_lt⟩)
  have hγ_le : conePolygonSliceSide .hyperbolic n a h t ≤ a := by
    rw [conePolygonSliceSide_hyperbolic]
    conv_rhs => rw [show a = 2 * (a / 2) by ring]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    exact (Real.artanh_le_artanh (by linarith) (Real.tanh_lt_one (a / 2)) harg_le).trans_eq
      (Real.artanh_tanh (a / 2))
  have htanh_γ : Real.tanh (conePolygonSliceSide .hyperbolic n a h t / 2) =
      Real.tan (Real.pi / n) * Real.sinh (conePolygonSliceApothem .hyperbolic n a h t) := by
    rw [conePolygonSliceSide_hyperbolic, show 2 * Real.artanh _ / 2 = Real.artanh _ by ring,
      Real.tanh_artanh ⟨by linarith, harg_lt⟩]
  have hapo : hypApothem n (conePolygonSliceSide .hyperbolic n a h t) =
      conePolygonSliceApothem .hyperbolic n a h t := by
    rw [hypApothem_def, htanh_γ, mul_div_cancel_left₀ _ htθ_pos.ne', Real.arsinh_sinh]
  exact ⟨hα0, hα_le, hγ0, hγ_le, hapo, htanh_γ⟩

/-- Cross-sectional regular $n$-gon at height `t` in `ModelSpace G 2` for non-Euclidean
geometries ($G \neq \mathrm{.euclidean}$; single apex point at `t = 0`). -/
def conePolygonSlice (G : GeometryKind) (hG : G ≠ .euclidean) (n : ℕ) (a h t : ℝ) :
    Set (ModelSpace G 2) :=
  if t = 0 then {ModelSpace.basePoint G 2}
  else regularPolygonDisk G hG n (conePolygonSliceSide G n a h t)

theorem conePolygonSlice_def (G : GeometryKind) (hG : G ≠ .euclidean) (n : ℕ) (a h t : ℝ) :
    conePolygonSlice G hG n a h t =
      if t = 0 then {ModelSpace.basePoint G 2}
      else regularPolygonDisk G hG n (conePolygonSliceSide G n a h t) := by rfl

@[simp] theorem conePolygonSlice_zero (G : GeometryKind) (hG : G ≠ .euclidean) (n : ℕ)
    (a h : ℝ) :
    conePolygonSlice G hG n a h 0 = {ModelSpace.basePoint G 2} := by
  simp [conePolygonSlice_def]

theorem conePolygonSlice_of_ne_zero (G : GeometryKind) (hG : G ≠ .euclidean) (n : ℕ) (a h : ℝ)
    {t : ℝ} (ht : t ≠ 0) :
    conePolygonSlice G hG n a h t =
      regularPolygonDisk G hG n (conePolygonSliceSide G n a h t) := by
  simp [conePolygonSlice_def, ht]

/-- Right cone in `ModelSpace G 3` over a regular $n$-gon of side length `a` and height `h` for
non-Euclidean geometries ($G \neq \mathrm{.euclidean}$), laminated along `coneAxisCurve G 2` by
`coneLeafEmbed G 2 t`. -/
def rightPolygonCone (G : GeometryKind) (hG : G ≠ .euclidean) (n : ℕ) (a h : ℝ) :
    Set (ModelSpace G 3) :=
  ⋃ t ∈ Icc 0 h, coneLeafEmbed G 2 t '' conePolygonSlice G hG n a h t

theorem rightPolygonCone_def (G : GeometryKind) (hG : G ≠ .euclidean) (n : ℕ) (a h : ℝ) :
    rightPolygonCone G hG n a h =
      ⋃ t ∈ Icc 0 h, coneLeafEmbed G 2 t '' conePolygonSlice G hG n a h t := by rfl

private lemma regularPolygonDisk_subset_closedBall_circumradius {G : GeometryKind}
    (hG : G ≠ .euclidean) {n : ℕ} (hm : 3 ≤ n) {a : ℝ} (ha0 : 0 < a)
    (hGa : G = .spherical ∧ a < 2 * Real.pi / n ∨ G = .hyperbolic) :
    regularPolygonDisk G hG n a ⊆
      Metric.closedBall (ModelSpace.basePoint G 2) (regularPolygonCircumradius G n a) := by
  rw [regularPolygonDisk_eq_iUnion_sectorImage hG hm ha0 hGa]
  refine iUnion_subset fun ⟨k, s⟩ ↦ ?_
  rw [sectorImage_def, baseSector_def]
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  obtain ⟨hu1, hu0⟩ := (mem_baseSectorDomain_iff G n a u).mp hu
  rw [Metric.mem_closedBall]
  let f : ModelSpace G 2 ≃ᵢ ModelSpace G 2 := sectorIso G n k s
  have hfix : f (ModelSpace.basePoint G 2) = ModelSpace.basePoint G 2 := by
    simp only [f, sectorIso_def]
    split_ifs <;> simp
  change dist (f (polarParam G hG u)) (ModelSpace.basePoint G 2) ≤ _
  rw [← hfix, f.dist_eq, polarParam_def, dist_comm]
  have hφ' : u 1 ∈ Icc (-(Real.pi / n)) (Real.pi / n) :=
    ⟨by linarith [hu1.1, (pi_div_mem_Ioo hm).1], hu1.2⟩
  rcases hGa with ⟨rfl, ha⟩ | rfl
  · obtain ⟨_, hr_lt, hrc, _⟩ := sphPolarRadius_props hm ha0 ha hφ'
    rw [dist_basePoint_polarPoint_spherical ⟨hu0.1, (hu0.2.trans hr_lt.le).trans (by linarith)⟩,
      regularPolygonCircumradius_spherical]
    exact hu0.2.trans hrc
  · obtain ⟨_, hrc, _⟩ := hypPolarRadius_props hm ha0 hφ'
    rw [dist_basePoint_polarPoint_hyperbolic hu0.1, regularPolygonCircumradius_hyperbolic]
    exact hu0.2.trans hrc

private lemma circumradius_le_of_apothem_le_spherical {n : ℕ} (hm : 3 ≤ n) {γ a : ℝ}
    (hγ0 : 0 < γ) (hγ : γ < 2 * Real.pi / n) (ha0 : 0 < a) (ha : a < 2 * Real.pi / n)
    (hle : sphApothem n γ ≤ sphApothem n a) :
    sphCircumradius n γ ≤ sphCircumradius n a := by
  have hθ := pi_div_mem_Ioo hm
  have hcosθ_pos : 0 < Real.cos (Real.pi / n) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, hθ.2], hθ.2⟩
  obtain ⟨_, hb_ltγ, _, _, _⟩ := sphApothem_props hm hγ0 hγ
  obtain ⟨_, hb_lta, _, _, _⟩ := sphApothem_props hm ha0 ha
  rw [sphCircumradius_def, sphCircumradius_def]
  refine Real.arctan_mono (div_le_div_of_nonneg_right ?_ hcosθ_pos.le)
  exact Real.strictMonoOn_tan.monotoneOn ⟨by linarith [Real.pi_pos], hb_ltγ⟩
    ⟨by linarith [Real.pi_pos], hb_lta⟩ hle

private lemma circumradius_le_of_apothem_le_hyperbolic {n : ℕ} (hm : 3 ≤ n) {γ a : ℝ}
    (hγ0 : 0 < γ) (ha0 : 0 < a) (hle : hypApothem n γ ≤ hypApothem n a) :
    hypCircumradius n γ ≤ hypCircumradius n a := by
  have hθ := pi_div_mem_Ioo hm
  have hcosθ_pos : 0 < Real.cos (Real.pi / n) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, hθ.2], hθ.2⟩
  obtain ⟨_, _, _, htanhγ, _⟩ := hypApothem_props hm hγ0
  obtain ⟨_, _, _, htanha, _⟩ := hypApothem_props hm ha0
  rw [hypCircumradius_def, hypCircumradius_def]
  have hq1 : Real.tanh (hypApothem n γ) / Real.cos (Real.pi / n) ≤
      Real.tanh (hypApothem n a) / Real.cos (Real.pi / n) :=
    div_le_div_of_nonneg_right ((le_iff_le_iff_lt_iff_lt.mpr Real.tanh_lt_tanh_iff).mpr hle)
      hcosθ_pos.le
  have hlow : -1 < Real.tanh (hypApothem n γ) / Real.cos (Real.pi / n) := by
    have hnn := div_nonneg (Real.tanh_nonneg (hypApothem_props hm hγ0).1.le) hcosθ_pos.le
    linarith
  exact Real.artanh_le_artanh hlow ((div_lt_one hcosθ_pos).mpr htanha) hq1

/-- Ambient geodesic closed-ball containment of `rightPolygonCone G hG n a h`
(`G ≠ .euclidean`). -/
theorem rightPolygonCone_subset_closedBall {G : GeometryKind} (hG : G ≠ .euclidean) {n : ℕ}
    (hm : 3 ≤ n) {a h : ℝ} (ha0 : 0 < a) (ha : G = .spherical → a < 2 * Real.pi / n)
    (hh0 : 0 < h) (hh_le : G = .spherical → h ≤ Real.pi / 2) :
    rightPolygonCone G hG n a h ⊆
      Metric.closedBall (ModelSpace.basePoint G 3) (regularPolygonCircumradius G n a + h) := by
  rintro y hy
  rw [rightPolygonCone_def, Set.mem_iUnion₂] at hy
  rcases hy with ⟨t, ht, q, hq, rfl⟩
  have hpi := Real.pi_pos
  have hc_nn : 0 ≤ regularPolygonCircumradius G n a := by
    cases G
    · exact False.elim (hG rfl)
    · rw [regularPolygonCircumradius_spherical]
      exact (sphCircumradius_props hm ha0 (ha rfl)).1.le
    · rw [regularPolygonCircumradius_hyperbolic]
      exact (hypCircumradius_props hm ha0).1.le
  have hdist_q : dist q (ModelSpace.basePoint G 2) ≤ regularPolygonCircumradius G n a := by
    by_cases ht0 : t = 0
    · subst ht0
      rw [conePolygonSlice_zero, Set.mem_singleton_iff] at hq
      rw [hq, dist_self]; exact hc_nn
    · rw [conePolygonSlice_of_ne_zero G hG n a h ht0] at hq
      have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      cases G
      · exact False.elim (hG rfl)
      · obtain ⟨_, _, hα_le, hγ0, _, hγ_lt, hapo, _⟩ :=
          conePolygonSliceSide_bounds_spherical hm ha0 (ha rfl) hh0 (hh_le rfl) htp ht.2
        have hsub := regularPolygonDisk_subset_closedBall_circumradius (by decide) hm hγ0
          (Or.inl ⟨rfl, hγ_lt⟩) hq
        rw [Metric.mem_closedBall, regularPolygonCircumradius_spherical] at hsub
        rw [regularPolygonCircumradius_spherical]
        exact hsub.trans (circumradius_le_of_apothem_le_spherical hm hγ0 hγ_lt ha0 (ha rfl)
          (hapo ▸ hα_le))
      · obtain ⟨_, hα_le, hγ0, _, hapo, _⟩ :=
          conePolygonSliceSide_bounds_hyperbolic hm ha0 hh0 htp ht.2
        have hsub := regularPolygonDisk_subset_closedBall_circumradius (by decide) hm hγ0
          (Or.inr rfl) hq
        rw [Metric.mem_closedBall, regularPolygonCircumradius_hyperbolic] at hsub
        rw [regularPolygonCircumradius_hyperbolic]
        exact hsub.trans (circumradius_le_of_apothem_le_hyperbolic hm hγ0 ha0 (hapo ▸ hα_le))
  have ht_dom : (G = .spherical ∧ t ∈ Icc 0 Real.pi) ∨ (G ≠ .spherical ∧ 0 ≤ t) := by
    cases G
    · exact False.elim (hG rfl)
    · exact Or.inl ⟨rfl, ht.1, ht.2.trans ((hh_le rfl).trans (by linarith))⟩
    · exact Or.inr ⟨by decide, ht.1⟩
  rw [Metric.mem_closedBall]
  exact (dist_coneLeafEmbed_basePoint_le ht_dom q).trans (by linarith [ht.2])

/-- Boundedness of `rightPolygonCone G hG n a h` (`G ≠ .euclidean`). -/
theorem isBounded_rightPolygonCone {G : GeometryKind} (hG : G ≠ .euclidean) {n : ℕ}
    (hm : 3 ≤ n) {a h : ℝ} (ha0 : 0 < a) (ha : G = .spherical → a < 2 * Real.pi / n)
    (hh0 : 0 < h) (hh_le : G = .spherical → h ≤ Real.pi / 2) :
    IsBounded (rightPolygonCone G hG n a h) :=
  Metric.isBounded_closedBall.subset
    (rightPolygonCone_subset_closedBall hG hm ha0 ha hh0 hh_le)

/-- Unit-density integrability on `rightPolygonCone G hG n a h` under `μHE[3]`. -/
theorem integrableOn_one_rightPolygonCone {G : GeometryKind} (hG : G ≠ .euclidean) {n : ℕ}
    (hm : 3 ≤ n) {a h : ℝ} (ha0 : 0 < a) (ha : G = .spherical → a < 2 * Real.pi / n)
    (hh0 : 0 < h) (hh_le : G = .spherical → h ≤ Real.pi / 2) :
    IntegrableOn (1 : ModelSpace G 3 → ℝ) (rightPolygonCone G hG n a h) μHE[3] :=
  (isBounded_and_integrableOn_one_of_subset_closedBall (by decide : 1 ≤ 3)
    (rightPolygonCone_subset_closedBall hG hm ha0 ha hh0 hh_le)).2

/-! ### 2. All Four Geodesic Right Triangles in `rightPolygonCone` (`pyramid.pdf_tex`) -/

private lemma polarPoint_apothem_mem_regularPolygonDisk {G : GeometryKind} (hG : G ≠ .euclidean)
    {n : ℕ} (hm : 3 ≤ n) {s : ℝ} (hs0 : 0 < s)
    (hGs : G = .spherical ∧ s < 2 * Real.pi / n ∨ G = .hyperbolic) :
    polarPoint G hG (regularPolygonApothem G n s) 0 ∈ regularPolygonDisk G hG n s := by
  have hmem : ![regularPolygonApothem G n s, (0 : ℝ)] ∈ baseSectorDomain G n s := by
    rw [mem_baseSectorDomain_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨⟨le_rfl, (pi_div_mem_Ioo hm).1.le⟩, ?_, ?_⟩
    · rcases hGs with ⟨rfl, hs⟩ | rfl
      · rw [regularPolygonApothem_spherical]; exact (sphApothem_props hm hs0 hs).1.le
      · rw [regularPolygonApothem_hyperbolic]; exact (hypApothem_props hm hs0).1.le
    · cases G
      · exact False.elim (hG rfl)
      · have hs : s < 2 * Real.pi / n := by
          rcases hGs with ⟨_, hs⟩ | hc
          · exact hs
          · cases hc
        have hprops := sphApothem_props hm hs0 hs
        rw [regularPolygonPolarRadius_spherical, Real.cos_zero, div_one,
          regularPolygonApothem_spherical]
        exact (Real.arctan_tan (by linarith [hprops.1, Real.pi_pos]) hprops.2.1).ge
      · rw [regularPolygonPolarRadius_hyperbolic, Real.cos_zero, div_one,
          regularPolygonApothem_hyperbolic]
        exact (Real.artanh_tanh _).ge
  refine baseSector_mem_regularPolygonDisk hG hm hs0 hGs ?_
  rw [baseSector_def]
  exact ⟨![regularPolygonApothem G n s, 0], hmem, by simp [polarParam_def]⟩

private lemma slice_base_triangle_spherical {n : ℕ} (hm : 3 ≤ n) {s : ℝ} (hs0 : 0 < s)
    (hs : s < 2 * Real.pi / n) :
    let A := ModelSpace.basePoint .spherical 2
    let C := polarPoint .spherical (by decide) (sphApothem n s) 0
    let B := regularPolygonVertex .spherical (by decide) n s ⟨0, by omega⟩
    IsRightAngleAt A C B ∧ dist A C = sphApothem n s ∧
      dist B C = s / 2 ∧ dist A B = sphCircumradius n s ∧
      geodesicAngle B A C = Real.pi / n ∧
      Real.tan (s / 2) = Real.tan (Real.pi / n) * Real.sin (sphApothem n s) := by
  dsimp only
  have hpi := Real.pi_pos
  have hθ := pi_div_mem_Ioo hm
  have hhalf_lt : s / 2 < Real.pi / 2 := (sph_params_bounds hm hs0 hs).2.1.trans hθ.2
  have hφ : Real.pi / n ∈ Icc (-(Real.pi / n)) (Real.pi / n) := ⟨by linarith [hθ.1], le_rfl⟩
  obtain ⟨hb0, hb_lt, _, htri, _⟩ := sphApothem_props hm hs0 hs
  obtain ⟨hc0, hc_lt, _⟩ := sphCircumradius_props hm hs0 hs
  obtain ⟨_, _, _, _, hright, _⟩ := sphPolarRadius_props hm hs0 hs hφ
  have hpol_eq : polarPoint .spherical (by decide)
      (regularPolygonPolarRadius .spherical n s (Real.pi / n)) (Real.pi / n) =
      regularPolygonVertex .spherical (by decide) n s ⟨0, by omega⟩ := by
    rw [regularPolygonVertex_def, regularPolygonCircumradius_spherical,
      regularPolygonPolarRadius_spherical, sphCircumradius_def]
    simp only [Nat.cast_zero, mul_zero, zero_div, zero_add]
  rw [hpol_eq] at hright
  have hdAC : dist (ModelSpace.basePoint .spherical 2)
      (polarPoint .spherical (by decide) (sphApothem n s) 0) = sphApothem n s :=
    dist_basePoint_polarPoint_spherical ⟨hb0.le, by linarith⟩ 0
  have hdAB : dist (ModelSpace.basePoint .spherical 2)
      (regularPolygonVertex .spherical (by decide) n s ⟨0, by omega⟩) =
      sphCircumradius n s := by
    rw [regularPolygonVertex_def, regularPolygonCircumradius_spherical, Fin.val_mk,
      Nat.cast_zero, mul_zero, zero_div, zero_add]
    exact dist_basePoint_polarPoint_spherical ⟨hc0.le, by linarith⟩ (Real.pi / n)
  have hcos_BC : Real.cos (dist (regularPolygonVertex .spherical (by decide) n s ⟨0, by omega⟩)
      (polarPoint .spherical (by decide) (sphApothem n s) 0)) =
      Real.cos (sphCircumradius n s) / Real.cos (sphApothem n s) := by
    have hpyth := cos_hypotenuse_spherical hright
    rw [hdAB, hdAC] at hpyth
    have hcb : 0 < Real.cos (sphApothem n s) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hb_lt⟩
    rw [eq_div_iff hcb.ne', hpyth]
  have hBC_pos : 0 < dist (regularPolygonVertex .spherical (by decide) n s ⟨0, by omega⟩)
      (polarPoint .spherical (by decide) (sphApothem n s) 0) := by
    have hcb : 0 < Real.cos (sphApothem n s) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hb_lt⟩
    have hlt : Real.cos (sphCircumradius n s) < Real.cos (sphApothem n s) := by
      have htan_lt : Real.tan (sphApothem n s) < Real.tan (sphCircumradius n s) := by
        rw [(sphCircumradius_props hm hs0 hs).2.2]
        have hcosθ_pos : 0 < Real.cos (Real.pi / n) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, hθ.2], hθ.2⟩
        have hcosθ_lt : Real.cos (Real.pi / n) < 1 := by
          rw [← Real.cos_zero]
          exact Real.strictAntiOn_cos ⟨le_rfl, by positivity⟩ ⟨hθ.1.le, by linarith [hθ.2]⟩
            hθ.1
        nlinarith [Real.tan_pos_of_pos_of_lt_pi_div_two hc0 hc_lt]
      have hb_lt_c : sphApothem n s < sphCircumradius n s :=
        (Real.strictMonoOn_tan.lt_iff_lt ⟨by linarith, hb_lt⟩ ⟨by linarith, hc_lt⟩).mp htan_lt
      exact Real.strictAntiOn_cos ⟨hb0.le, by linarith⟩ ⟨hc0.le, by linarith⟩ hb_lt_c
    have hcos_lt : Real.cos (dist (regularPolygonVertex .spherical (by decide) n s ⟨0, by omega⟩)
        (polarPoint .spherical (by decide) (sphApothem n s) 0)) < 1 := by
      rw [hcos_BC]; exact (div_lt_one hcb).mpr hlt
    have hI := ModelSpace.dist_spherical_mem_Icc
      (regularPolygonVertex .spherical (by decide) n s ⟨0, by omega⟩)
      (polarPoint .spherical (by decide) (sphApothem n s) 0)
    exact lt_of_le_of_ne hI.1 fun h0 ↦ by rw [← h0, Real.cos_zero] at hcos_lt; linarith
  have hBC_lt : dist (regularPolygonVertex .spherical (by decide) n s ⟨0, by omega⟩)
      (polarPoint .spherical (by decide) (sphApothem n s) 0) < Real.pi / 2 := by
    have hcb : 0 < Real.cos (sphApothem n s) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hb_lt⟩
    have hcc : 0 < Real.cos (sphCircumradius n s) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hc_lt⟩
    have hcos_pos : 0 < Real.cos
        (dist (regularPolygonVertex .spherical (by decide) n s ⟨0, by omega⟩)
          (polarPoint .spherical (by decide) (sphApothem n s) 0)) := by
      rw [hcos_BC]; exact div_pos hcc hcb
    by_contra hge; push Not at hge
    have hle := Real.antitoneOn_cos ⟨by positivity, by linarith⟩
      (ModelSpace.dist_spherical_mem_Icc _ _) hge
    rw [Real.cos_pi_div_two] at hle; linarith
  have htri_law := spherical_right_triangle_laws hright hBC_pos hBC_lt (by rwa [hdAC])
    (by rwa [hdAC])
  have hang : geodesicAngle (regularPolygonVertex .spherical (by decide) n s ⟨0, by omega⟩)
      (ModelSpace.basePoint .spherical 2)
      (polarPoint .spherical (by decide) (sphApothem n s) 0) = Real.pi / n := by
    rw [regularPolygonVertex_def, regularPolygonCircumradius_spherical, Fin.val_mk,
      Nat.cast_zero, mul_zero, zero_div, zero_add]
    exact geodesicAngle_polarPoint_spherical ⟨hb0, by linarith⟩ ⟨hc0, by linarith⟩
      ⟨hθ.1.le, by linarith [hθ.2]⟩
  have hdBC : dist (regularPolygonVertex .spherical (by decide) n s ⟨0, by omega⟩)
      (polarPoint .spherical (by decide) (sphApothem n s) 0) = s / 2 := by
    have htan := htri_law.2.2.2.1
    rw [hang, hdAC, ← htri] at htan
    exact Real.strictMonoOn_tan.injOn ⟨by linarith [hBC_pos], hBC_lt⟩
      ⟨by linarith, hhalf_lt⟩ htan
  exact ⟨hright, hdAC, hdBC, hdAB, hang, htri⟩

private lemma slice_base_triangle_hyperbolic {n : ℕ} (hm : 3 ≤ n) {s : ℝ} (hs0 : 0 < s) :
    let A := ModelSpace.basePoint .hyperbolic 2
    let C := polarPoint .hyperbolic (by decide) (hypApothem n s) 0
    let B := regularPolygonVertex .hyperbolic (by decide) n s ⟨0, by omega⟩
    IsRightAngleAt A C B ∧ dist A C = hypApothem n s ∧
      dist B C = s / 2 ∧ dist A B = hypCircumradius n s ∧
      geodesicAngle B A C = Real.pi / n ∧
      Real.tanh (s / 2) = Real.tan (Real.pi / n) * Real.sinh (hypApothem n s) := by
  dsimp only
  have hpi := Real.pi_pos
  have hθ := pi_div_mem_Ioo hm
  have hφ : Real.pi / n ∈ Icc (-(Real.pi / n)) (Real.pi / n) := ⟨by linarith [hθ.1], le_rfl⟩
  obtain ⟨hb0, _, htri, _, _⟩ := hypApothem_props hm hs0
  obtain ⟨hc0, htanhc⟩ := hypCircumradius_props hm hs0
  obtain ⟨_, _, _, hright, _⟩ := hypPolarRadius_props hm hs0 hφ
  have hpol_eq : polarPoint .hyperbolic (by decide)
      (regularPolygonPolarRadius .hyperbolic n s (Real.pi / n)) (Real.pi / n) =
      regularPolygonVertex .hyperbolic (by decide) n s ⟨0, by omega⟩ := by
    rw [regularPolygonVertex_def, regularPolygonCircumradius_hyperbolic,
      regularPolygonPolarRadius_hyperbolic, hypCircumradius_def]
    simp only [Nat.cast_zero, mul_zero, zero_div, zero_add]
  rw [hpol_eq] at hright
  have hdAC : dist (ModelSpace.basePoint .hyperbolic 2)
      (polarPoint .hyperbolic (by decide) (hypApothem n s) 0) = hypApothem n s :=
    dist_basePoint_polarPoint_hyperbolic hb0.le 0
  have hdAB : dist (ModelSpace.basePoint .hyperbolic 2)
      (regularPolygonVertex .hyperbolic (by decide) n s ⟨0, by omega⟩) =
      hypCircumradius n s := by
    rw [regularPolygonVertex_def, regularPolygonCircumradius_hyperbolic, Fin.val_mk,
      Nat.cast_zero, mul_zero, zero_div, zero_add]
    exact dist_basePoint_polarPoint_hyperbolic hc0.le (Real.pi / n)
  have hBC_pos : 0 < dist (regularPolygonVertex .hyperbolic (by decide) n s ⟨0, by omega⟩)
      (polarPoint .hyperbolic (by decide) (hypApothem n s) 0) := by
    refine lt_of_le_of_ne dist_nonneg fun h0 ↦ ?_
    have hBC_eq := dist_eq_zero.mp h0.symm
    rw [hBC_eq, hdAC] at hdAB
    have htan_lt : Real.tanh (hypApothem n s) < Real.tanh (hypCircumradius n s) := by
      have htb_pos : 0 < Real.tanh (hypApothem n s) := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_pos (Real.sinh_pos_iff.mpr hb0) (Real.cosh_pos _)
      have hcosθ_lt : Real.cos (Real.pi / n) < 1 := by
        rw [← Real.cos_zero]
        exact Real.strictAntiOn_cos ⟨le_rfl, by positivity⟩ ⟨hθ.1.le, by linarith [hθ.2]⟩ hθ.1
      have htc_pos : 0 < Real.tanh (hypCircumradius n s) := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_pos (Real.sinh_pos_iff.mpr hc0) (Real.cosh_pos _)
      rw [htanhc]; nlinarith
    rw [hdAB] at htan_lt
    exact htan_lt.ne rfl
  have htri_law := hyperbolic_right_triangle_laws hright hBC_pos (by rwa [hdAC])
  have hang : geodesicAngle (regularPolygonVertex .hyperbolic (by decide) n s ⟨0, by omega⟩)
      (ModelSpace.basePoint .hyperbolic 2)
      (polarPoint .hyperbolic (by decide) (hypApothem n s) 0) = Real.pi / n := by
    rw [regularPolygonVertex_def, regularPolygonCircumradius_hyperbolic, Fin.val_mk,
      Nat.cast_zero, mul_zero, zero_div, zero_add]
    exact geodesicAngle_polarPoint_hyperbolic hb0 hc0 ⟨hθ.1.le, by linarith [hθ.2]⟩
  have hdBC : dist (regularPolygonVertex .hyperbolic (by decide) n s ⟨0, by omega⟩)
      (polarPoint .hyperbolic (by decide) (hypApothem n s) 0) = s / 2 := by
    have htanh := htri_law.2.2.2.1
    rw [hang, hdAC, ← htri] at htanh
    exact Real.tanh_injective htanh
  exact ⟨hright, hdAC, hdBC, hdAB, hang, htri⟩

/-- **Spherical right-cone polygon triangle laws (`pyramid.pdf_tex`, Subsection 5.4.4)**:
all four geodesic right triangles $\triangle OAC, \triangle OA'C', \triangle ABC, \triangle A'B'C'$
inside `rightPolygonCone .spherical (by decide) n a h`, together with the slice apothem/side-length
identities and $\cot^2 b = \tan^2(\pi/n)\cot^2(a/2) - 1$. -/
theorem rightPolygonCone_triangle_laws_spherical {n : ℕ} (hm : 3 ≤ n) {a h t : ℝ} (ha0 : 0 < a)
    (ha : a < 2 * Real.pi / n) (hh0 : 0 < h) (hh_lt : h < Real.pi / 2) (ht0 : 0 < t)
    (hth : t ≤ h) :
    let O := coneAxisCurve .spherical 2 0
    let A := coneAxisCurve .spherical 2 h
    let C := coneLeafEmbed .spherical 2 h (polarPoint .spherical (by decide) (sphApothem n a) 0)
    let B := coneLeafEmbed .spherical 2 h
      (regularPolygonVertex .spherical (by decide) n a ⟨0, by omega⟩)
    let A' := coneAxisCurve .spherical 2 t
    let α := conePolygonSliceApothem .spherical n a h t
    let γ := conePolygonSliceSide .spherical n a h t
    let C' := coneLeafEmbed .spherical 2 t (polarPoint .spherical (by decide) α 0)
    let B' := coneLeafEmbed .spherical 2 t
      (regularPolygonVertex .spherical (by decide) n γ ⟨0, by omega⟩)
    let b := sphApothem n a
    let φ := coneApexAngle .spherical b h
    O ∈ rightPolygonCone .spherical (by decide) n a h ∧
    A ∈ rightPolygonCone .spherical (by decide) n a h ∧
    C ∈ rightPolygonCone .spherical (by decide) n a h ∧
    B ∈ rightPolygonCone .spherical (by decide) n a h ∧
    A' ∈ rightPolygonCone .spherical (by decide) n a h ∧
    C' ∈ rightPolygonCone .spherical (by decide) n a h ∧
    B' ∈ rightPolygonCone .spherical (by decide) n a h ∧
    IsRightAngleAt O A C ∧ IsRightAngleAt O A' C' ∧
    dist C A = b ∧ dist O A = h ∧ dist C' A' = α ∧ dist O A' = t ∧
    geodesicAngle C O A = φ ∧ geodesicAngle C' O A' = φ ∧
    (Real.tan φ)⁻¹ = (Real.tan b)⁻¹ * Real.sin h ∧
    (Real.tan φ)⁻¹ = (Real.tan α)⁻¹ * Real.sin t ∧
    Real.sin α ^ 2 = (1 + (Real.tan b)⁻¹ ^ 2 * Real.sin h ^ 2 * (Real.sin t)⁻¹ ^ 2)⁻¹ ∧
    IsRightAngleAt A C B ∧ dist A C = b ∧ dist B C = a / 2 ∧
    dist A B = sphCircumradius n a ∧ geodesicAngle B A C = Real.pi / n ∧
    IsRightAngleAt A' C' B' ∧ dist A' C' = α ∧ dist B' C' = γ / 2 ∧
    dist A' B' = sphCircumradius n γ ∧ geodesicAngle B' A' C' = Real.pi / n ∧
    Real.tan (γ / 2) = Real.tan (Real.pi / n) * Real.sin α ∧
    (Real.tan b)⁻¹ ^ 2 = Real.tan (Real.pi / n) ^ 2 * (Real.tan (a / 2))⁻¹ ^ 2 - 1 := by
  dsimp only
  have hpi := Real.pi_pos
  obtain ⟨hb0, hb_lt, _, _, hcotb⟩ := sphApothem_props hm ha0 ha
  obtain ⟨hα0, hα_lt, _, hγ0, _, hγ_lt, hapo, htan_γ⟩ :=
    conePolygonSliceSide_bounds_spherical hm ha0 ha hh0 hh_lt.le ht0 hth
  set α := conePolygonSliceApothem .spherical n a h t
  set γ := conePolygonSliceSide .spherical n a h t
  set b := sphApothem n a
  have hα_def : α = coneSliceRadius .spherical b h t := by simp [α, b]
  have hcons0 (r : ℝ) : (![r, 0] : Fin 2 → ℝ) = Fin.cons r (fun _ : Fin 1 ↦ 0) := by
    ext i; fin_cases i <;> rfl
  have hC_eq : coneLeafEmbed .spherical 2 h (polarPoint .spherical (by decide) b 0) =
      pappusLeafParam (by decide) (coneAxisFrame .spherical 2 h)
        (Fin.cons b (fun _ : Fin 1 ↦ 0)) := by
    rw [polarPoint_def, ← hcons0, coneLeafEmbed_stdParamModel_ne_euclidean]
  have hC'_eq : coneLeafEmbed .spherical 2 t (polarPoint .spherical (by decide) α 0) =
      pappusLeafParam (by decide) (coneAxisFrame .spherical 2 t)
        (Fin.cons α (fun _ : Fin 1 ↦ 0)) := by
    rw [polarPoint_def, ← hcons0, coneLeafEmbed_stdParamModel_ne_euclidean]
  have hcone_tri := right_cone_triangle_laws_spherical (k := 1) hb0 hb_lt hh0 hh_lt ht0 hth
    (fun _ : Fin 1 ↦ 0)
  have hO_mem : coneAxisCurve .spherical 2 0 ∈
      rightPolygonCone .spherical (by decide) n a h := by
    refine Set.mem_biUnion ⟨le_rfl, hh0.le⟩ ?_
    rw [← coneLeafEmbed_basePoint]
    exact Set.mem_image_of_mem _ (by simp)
  have hA_mem : coneAxisCurve .spherical 2 h ∈
      rightPolygonCone .spherical (by decide) n a h := by
    refine Set.mem_biUnion ⟨hh0.le, le_rfl⟩ ?_
    rw [← coneLeafEmbed_basePoint]
    refine Set.mem_image_of_mem _ ?_
    rw [conePolygonSlice_of_ne_zero .spherical (by decide) _ _ _ hh0.ne',
      conePolygonSliceSide_self_spherical hm ha0 ha hh0 (by linarith)]
    exact (mem_regularPolygonDisk_nonEuclidean_iff (by decide) n a _).mpr fun k ↦ by
      rw [← polarPoint_zero .spherical (by decide) 0,
        ambientBilin_polarPoint_edgeNormal (by decide)]
      simp only [sinX_spherical, cosX_spherical, Real.sin_zero, Real.cos_zero, zero_mul, one_mul,
        sub_zero, regularPolygonApothem_spherical]
      exact (Real.sin_pos_of_pos_of_lt_pi hb0 (by linarith [hb_lt])).le
  have hA'_mem : coneAxisCurve .spherical 2 t ∈
      rightPolygonCone .spherical (by decide) n a h := by
    refine Set.mem_biUnion ⟨ht0.le, hth⟩ ?_
    rw [← coneLeafEmbed_basePoint]
    refine Set.mem_image_of_mem _ ?_
    rw [conePolygonSlice_of_ne_zero .spherical (by decide) _ _ _ ht0.ne']
    exact (mem_regularPolygonDisk_nonEuclidean_iff (by decide) n γ _).mpr fun k ↦ by
      rw [← polarPoint_zero .spherical (by decide) 0,
        ambientBilin_polarPoint_edgeNormal (by decide)]
      simp only [sinX_spherical, cosX_spherical, Real.sin_zero, Real.cos_zero, zero_mul, one_mul,
        sub_zero, regularPolygonApothem_spherical, hapo]
      exact (Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [hα_lt])).le
  have hC_mem : coneLeafEmbed .spherical 2 h (polarPoint .spherical (by decide) b 0) ∈
      rightPolygonCone .spherical (by decide) n a h := by
    refine Set.mem_biUnion ⟨hh0.le, le_rfl⟩ (Set.mem_image_of_mem _ ?_)
    rw [conePolygonSlice_of_ne_zero .spherical (by decide) _ _ _ hh0.ne',
      conePolygonSliceSide_self_spherical hm ha0 ha hh0 (by linarith)]
    simpa using polarPoint_apothem_mem_regularPolygonDisk (G := .spherical) (by decide) hm ha0
      (Or.inl ⟨rfl, ha⟩)
  have hB_mem : coneLeafEmbed .spherical 2 h
      (regularPolygonVertex .spherical (by decide) n a ⟨0, by omega⟩) ∈
      rightPolygonCone .spherical (by decide) n a h := by
    refine Set.mem_biUnion ⟨hh0.le, le_rfl⟩ (Set.mem_image_of_mem _ ?_)
    rw [conePolygonSlice_of_ne_zero .spherical (by decide) _ _ _ hh0.ne',
      conePolygonSliceSide_self_spherical hm ha0 ha hh0 (by linarith)]
    exact regularPolygonVertex_mem_regularPolygonDisk (by decide) hm ha0
      (Or.inl ⟨rfl, ha⟩) ⟨0, by omega⟩
  have hC'_mem : coneLeafEmbed .spherical 2 t (polarPoint .spherical (by decide) α 0) ∈
      rightPolygonCone .spherical (by decide) n a h := by
    refine Set.mem_biUnion ⟨ht0.le, hth⟩ (Set.mem_image_of_mem _ ?_)
    rw [conePolygonSlice_of_ne_zero .spherical (by decide) _ _ _ ht0.ne']
    have hp := polarPoint_apothem_mem_regularPolygonDisk (G := .spherical) (by decide) hm hγ0
      (Or.inl ⟨rfl, hγ_lt⟩)
    rwa [regularPolygonApothem_spherical, hapo] at hp
  have hB'_mem : coneLeafEmbed .spherical 2 t
      (regularPolygonVertex .spherical (by decide) n γ ⟨0, by omega⟩) ∈
      rightPolygonCone .spherical (by decide) n a h := by
    refine Set.mem_biUnion ⟨ht0.le, hth⟩ (Set.mem_image_of_mem _ ?_)
    rw [conePolygonSlice_of_ne_zero .spherical (by decide) _ _ _ ht0.ne']
    exact regularPolygonVertex_mem_regularPolygonDisk (by decide) hm hγ0
      (Or.inl ⟨rfl, hγ_lt⟩) ⟨0, by omega⟩
  have hsin_sq : Real.sin α ^ 2 =
      (1 + (Real.tan b)⁻¹ ^ 2 * Real.sin h ^ 2 * (Real.sin t)⁻¹ ^ 2)⁻¹ := by
    have ht_oo : t ∈ Ioo 0 (Real.pi / 2) := ⟨ht0, hth.trans_lt hh_lt⟩
    rw [hα_def, sin_sq_coneSliceRadius_spherical hb0 hb_lt hh0 (by linarith),
      sin_sq_div_sin_sq_add_sq_eq_inv (by linarith) ht_oo]
    congr 1; ring
  have htri_base := slice_base_triangle_spherical hm ha0 ha
  have htri_slice := slice_base_triangle_spherical hm hγ0 hγ_lt
  rw [hapo] at htri_slice
  have hiso_h := isometry_coneLeafEmbed .spherical 2 h
  have hiso_t := isometry_coneLeafEmbed .spherical 2 t
  have hC_base_ne : sinX .spherical (dist (ModelSpace.basePoint .spherical 2)
      (polarPoint .spherical (by decide) b 0)) ≠ 0 := by
    rw [sinX_spherical, dist_basePoint_polarPoint_spherical ⟨hb0.le, by linarith⟩ 0]
    exact (Real.sin_pos_of_pos_of_lt_pi hb0 (by linarith [hb_lt])).ne'
  have hB_base_ne : sinX .spherical (dist (ModelSpace.basePoint .spherical 2)
      (regularPolygonVertex .spherical (by decide) n a ⟨0, by omega⟩)) ≠ 0 := by
    rw [sinX_spherical, htri_base.2.2.2.1]
    have hc := sphCircumradius_props hm ha0 ha
    exact (Real.sin_pos_of_pos_of_lt_pi hc.1 (by linarith [hc.2.1])).ne'
  have hC'_base_ne : sinX .spherical (dist (ModelSpace.basePoint .spherical 2)
      (polarPoint .spherical (by decide) α 0)) ≠ 0 := by
    rw [sinX_spherical, dist_basePoint_polarPoint_spherical ⟨hα0.le, by linarith⟩ 0]
    exact (Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [hα_lt])).ne'
  have hB'_base_ne : sinX .spherical (dist (ModelSpace.basePoint .spherical 2)
      (regularPolygonVertex .spherical (by decide) n γ ⟨0, by omega⟩)) ≠ 0 := by
    rw [sinX_spherical, htri_slice.2.2.2.1]
    have hc := sphCircumradius_props hm hγ0 hγ_lt
    exact (Real.sin_pos_of_pos_of_lt_pi hc.1 (by linarith [hc.2.1])).ne'
  refine ⟨hO_mem, hA_mem, hC_mem, hB_mem, hA'_mem, hC'_mem, hB'_mem,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hsin_sq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, htan_γ,
    (by rw [show b = sphApothem n a from rfl, hcotb]; ring)⟩
  · rw [hC_eq]; exact hcone_tri.2.1
  · rw [hC'_eq, hα_def]; exact hcone_tri.1
  · rw [hC_eq]; exact hcone_tri.2.2.2.2.1
  · exact hcone_tri.2.2.2.2.2.1
  · rw [hC'_eq, hα_def]; exact hcone_tri.2.2.1
  · exact hcone_tri.2.2.2.1
  · rw [hC_eq]; exact hcone_tri.2.2.2.2.2.2.2.2.1
  · rw [hC'_eq, hα_def]; exact hcone_tri.2.2.2.2.2.2.2.1
  · exact hcone_tri.2.2.2.2.2.2.2.2.2.1
  · rw [hα_def]; exact hcone_tri.2.2.2.2.2.2.2.2.2.2
  · rw [← coneLeafEmbed_basePoint]
    exact (isRightAngleAt_coneLeafEmbed (by decide) 2 h _ _ _).mpr htri_base.1
  · rw [← coneLeafEmbed_basePoint, hiso_h.dist_eq]; exact htri_base.2.1
  · rw [hiso_h.dist_eq]; exact htri_base.2.2.1
  · rw [← coneLeafEmbed_basePoint, hiso_h.dist_eq]; exact htri_base.2.2.2.1
  · rw [← coneLeafEmbed_basePoint]
    exact (geodesicAngle_coneLeafEmbed (by decide) 2 h hB_base_ne hC_base_ne).trans
      htri_base.2.2.2.2.1
  · rw [← coneLeafEmbed_basePoint]
    exact (isRightAngleAt_coneLeafEmbed (by decide) 2 t _ _ _).mpr htri_slice.1
  · rw [← coneLeafEmbed_basePoint, hiso_t.dist_eq]; exact htri_slice.2.1
  · rw [hiso_t.dist_eq]; exact htri_slice.2.2.1
  · rw [← coneLeafEmbed_basePoint, hiso_t.dist_eq]; exact htri_slice.2.2.2.1
  · rw [← coneLeafEmbed_basePoint]
    exact (geodesicAngle_coneLeafEmbed (by decide) 2 t hB'_base_ne hC'_base_ne).trans
      htri_slice.2.2.2.2.1

/-- **Hyperbolic right-cone polygon triangle laws (`pyramid.pdf_tex`, Subsection 5.4.4)**:
all four geodesic right triangles $\triangle OAC, \triangle OA'C', \triangle ABC, \triangle A'B'C'$
inside `rightPolygonCone .hyperbolic (by decide) n a h`, together with the slice apothem/side-length
identities and $\coth^2 b = \tan^2(\pi/n)\coth^2(a/2) + 1$. -/
theorem rightPolygonCone_triangle_laws_hyperbolic {n : ℕ} (hm : 3 ≤ n) {a h t : ℝ} (ha0 : 0 < a)
    (hh0 : 0 < h) (ht0 : 0 < t) (hth : t ≤ h) :
    let O := coneAxisCurve .hyperbolic 2 0
    let A := coneAxisCurve .hyperbolic 2 h
    let C := coneLeafEmbed .hyperbolic 2 h
      (polarPoint .hyperbolic (by decide) (hypApothem n a) 0)
    let B := coneLeafEmbed .hyperbolic 2 h
      (regularPolygonVertex .hyperbolic (by decide) n a ⟨0, by omega⟩)
    let A' := coneAxisCurve .hyperbolic 2 t
    let α := conePolygonSliceApothem .hyperbolic n a h t
    let γ := conePolygonSliceSide .hyperbolic n a h t
    let C' := coneLeafEmbed .hyperbolic 2 t (polarPoint .hyperbolic (by decide) α 0)
    let B' := coneLeafEmbed .hyperbolic 2 t
      (regularPolygonVertex .hyperbolic (by decide) n γ ⟨0, by omega⟩)
    let b := hypApothem n a
    let φ := coneApexAngle .hyperbolic b h
    O ∈ rightPolygonCone .hyperbolic (by decide) n a h ∧
    A ∈ rightPolygonCone .hyperbolic (by decide) n a h ∧
    C ∈ rightPolygonCone .hyperbolic (by decide) n a h ∧
    B ∈ rightPolygonCone .hyperbolic (by decide) n a h ∧
    A' ∈ rightPolygonCone .hyperbolic (by decide) n a h ∧
    C' ∈ rightPolygonCone .hyperbolic (by decide) n a h ∧
    B' ∈ rightPolygonCone .hyperbolic (by decide) n a h ∧
    IsRightAngleAt O A C ∧ IsRightAngleAt O A' C' ∧
    dist C A = b ∧ dist O A = h ∧ dist C' A' = α ∧ dist O A' = t ∧
    geodesicAngle C O A = φ ∧ geodesicAngle C' O A' = φ ∧
    (Real.tan φ)⁻¹ = (Real.tanh b)⁻¹ * Real.sinh h ∧
    (Real.tan φ)⁻¹ = (Real.tanh α)⁻¹ * Real.sinh t ∧
    Real.sinh α ^ 2 = (-1 + (Real.tanh b)⁻¹ ^ 2 * Real.sinh h ^ 2 * (Real.sinh t)⁻¹ ^ 2)⁻¹ ∧
    IsRightAngleAt A C B ∧ dist A C = b ∧ dist B C = a / 2 ∧
    dist A B = hypCircumradius n a ∧ geodesicAngle B A C = Real.pi / n ∧
    IsRightAngleAt A' C' B' ∧ dist A' C' = α ∧ dist B' C' = γ / 2 ∧
    dist A' B' = hypCircumradius n γ ∧ geodesicAngle B' A' C' = Real.pi / n ∧
    Real.tanh (γ / 2) = Real.tan (Real.pi / n) * Real.sinh α ∧
    (Real.tanh b)⁻¹ ^ 2 = Real.tan (Real.pi / n) ^ 2 * (Real.tanh (a / 2))⁻¹ ^ 2 + 1 := by
  dsimp only
  obtain ⟨hb0, _, _, _, hcothb⟩ := hypApothem_props hm ha0
  obtain ⟨hα0, _, hγ0, _, hapo, htanh_γ⟩ :=
    conePolygonSliceSide_bounds_hyperbolic hm ha0 hh0 ht0 hth
  set α := conePolygonSliceApothem .hyperbolic n a h t
  set γ := conePolygonSliceSide .hyperbolic n a h t
  set b := hypApothem n a
  have hα_def : α = coneSliceRadius .hyperbolic b h t := by simp [α, b]
  have hcons0 (r : ℝ) : (![r, 0] : Fin 2 → ℝ) = Fin.cons r (fun _ : Fin 1 ↦ 0) := by
    ext i; fin_cases i <;> rfl
  have hC_eq : coneLeafEmbed .hyperbolic 2 h (polarPoint .hyperbolic (by decide) b 0) =
      pappusLeafParam (by decide) (coneAxisFrame .hyperbolic 2 h)
        (Fin.cons b (fun _ : Fin 1 ↦ 0)) := by
    rw [polarPoint_def, ← hcons0, coneLeafEmbed_stdParamModel_ne_euclidean]
  have hC'_eq : coneLeafEmbed .hyperbolic 2 t (polarPoint .hyperbolic (by decide) α 0) =
      pappusLeafParam (by decide) (coneAxisFrame .hyperbolic 2 t)
        (Fin.cons α (fun _ : Fin 1 ↦ 0)) := by
    rw [polarPoint_def, ← hcons0, coneLeafEmbed_stdParamModel_ne_euclidean]
  have hcone_tri := right_cone_triangle_laws_hyperbolic (k := 1) hb0 hh0 ht0 hth
    (fun _ : Fin 1 ↦ 0)
  have hO_mem : coneAxisCurve .hyperbolic 2 0 ∈
      rightPolygonCone .hyperbolic (by decide) n a h := by
    refine Set.mem_biUnion ⟨le_rfl, hh0.le⟩ ?_
    rw [← coneLeafEmbed_basePoint]
    exact Set.mem_image_of_mem _ (by simp)
  have hA_mem : coneAxisCurve .hyperbolic 2 h ∈
      rightPolygonCone .hyperbolic (by decide) n a h := by
    refine Set.mem_biUnion ⟨hh0.le, le_rfl⟩ ?_
    rw [← coneLeafEmbed_basePoint]
    refine Set.mem_image_of_mem _ ?_
    rw [conePolygonSlice_of_ne_zero .hyperbolic (by decide) _ _ _ hh0.ne',
      conePolygonSliceSide_self_hyperbolic hm ha0 hh0]
    exact (mem_regularPolygonDisk_nonEuclidean_iff (by decide) n a _).mpr fun k ↦ by
      rw [← polarPoint_zero .hyperbolic (by decide) 0,
        ambientBilin_polarPoint_edgeNormal (by decide)]
      simp only [sinX_hyperbolic, cosX_hyperbolic, Real.sinh_zero, Real.cosh_zero, zero_mul,
        one_mul, sub_zero, regularPolygonApothem_hyperbolic]
      exact (Real.sinh_pos_iff.mpr hb0).le
  have hA'_mem : coneAxisCurve .hyperbolic 2 t ∈
      rightPolygonCone .hyperbolic (by decide) n a h := by
    refine Set.mem_biUnion ⟨ht0.le, hth⟩ ?_
    rw [← coneLeafEmbed_basePoint]
    refine Set.mem_image_of_mem _ ?_
    rw [conePolygonSlice_of_ne_zero .hyperbolic (by decide) _ _ _ ht0.ne']
    exact (mem_regularPolygonDisk_nonEuclidean_iff (by decide) n γ _).mpr fun k ↦ by
      rw [← polarPoint_zero .hyperbolic (by decide) 0,
        ambientBilin_polarPoint_edgeNormal (by decide)]
      simp only [sinX_hyperbolic, cosX_hyperbolic, Real.sinh_zero, Real.cosh_zero, zero_mul,
        one_mul, sub_zero, regularPolygonApothem_hyperbolic, hapo]
      exact (Real.sinh_pos_iff.mpr hα0).le
  have hC_mem : coneLeafEmbed .hyperbolic 2 h (polarPoint .hyperbolic (by decide) b 0) ∈
      rightPolygonCone .hyperbolic (by decide) n a h := by
    refine Set.mem_biUnion ⟨hh0.le, le_rfl⟩ (Set.mem_image_of_mem _ ?_)
    rw [conePolygonSlice_of_ne_zero .hyperbolic (by decide) _ _ _ hh0.ne',
      conePolygonSliceSide_self_hyperbolic hm ha0 hh0]
    simpa using polarPoint_apothem_mem_regularPolygonDisk (G := .hyperbolic) (by decide) hm ha0
      (Or.inr rfl)
  have hB_mem : coneLeafEmbed .hyperbolic 2 h
      (regularPolygonVertex .hyperbolic (by decide) n a ⟨0, by omega⟩) ∈
      rightPolygonCone .hyperbolic (by decide) n a h := by
    refine Set.mem_biUnion ⟨hh0.le, le_rfl⟩ (Set.mem_image_of_mem _ ?_)
    rw [conePolygonSlice_of_ne_zero .hyperbolic (by decide) _ _ _ hh0.ne',
      conePolygonSliceSide_self_hyperbolic hm ha0 hh0]
    exact regularPolygonVertex_mem_regularPolygonDisk (by decide) hm ha0
      (Or.inr rfl) ⟨0, by omega⟩
  have hC'_mem : coneLeafEmbed .hyperbolic 2 t (polarPoint .hyperbolic (by decide) α 0) ∈
      rightPolygonCone .hyperbolic (by decide) n a h := by
    refine Set.mem_biUnion ⟨ht0.le, hth⟩ (Set.mem_image_of_mem _ ?_)
    rw [conePolygonSlice_of_ne_zero .hyperbolic (by decide) _ _ _ ht0.ne']
    have hp := polarPoint_apothem_mem_regularPolygonDisk (G := .hyperbolic) (by decide) hm hγ0
      (Or.inr rfl)
    rwa [regularPolygonApothem_hyperbolic, hapo] at hp
  have hB'_mem : coneLeafEmbed .hyperbolic 2 t
      (regularPolygonVertex .hyperbolic (by decide) n γ ⟨0, by omega⟩) ∈
      rightPolygonCone .hyperbolic (by decide) n a h := by
    refine Set.mem_biUnion ⟨ht0.le, hth⟩ (Set.mem_image_of_mem _ ?_)
    rw [conePolygonSlice_of_ne_zero .hyperbolic (by decide) _ _ _ ht0.ne']
    exact regularPolygonVertex_mem_regularPolygonDisk (by decide) hm hγ0
      (Or.inr rfl) ⟨0, by omega⟩
  have hsh_sq : Real.sinh α ^ 2 =
      (-1 + (Real.tanh b)⁻¹ ^ 2 * Real.sinh h ^ 2 * (Real.sinh t)⁻¹ ^ 2)⁻¹ := by
    rcases eq_or_lt_of_le hth with rfl | ht_lt
    · have htb_pos : 0 < Real.tanh b := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_pos (Real.sinh_pos_iff.mpr hb0) (Real.cosh_pos _)
      have hsh_pos : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht0
      have hα_b : α = b := by
        rw [hα_def]
        exact coneSliceRadius_self (G := .hyperbolic) (fun hc ↦ by cases hc)
          (fun hc ↦ by cases hc) ht0.ne'
      rw [hα_b, show (-1 + (Real.tanh b)⁻¹ ^ 2 * Real.sinh t ^ 2 * (Real.sinh t)⁻¹ ^ 2) =
        (Real.tanh b)⁻¹ ^ 2 - 1 by field_simp [hsh_pos.ne']; ring]
      rw [Real.tanh_eq_sinh_div_cosh, inv_div, div_pow]
      have hsb_pos : 0 < Real.sinh b := Real.sinh_pos_iff.mpr hb0
      field_simp [hsb_pos.ne']
      have hc := Real.cosh_sq_sub_sinh_sq b
      linear_combination hc
    · have ht_oo : t ∈ Ioo 0 h := ⟨ht0, ht_lt⟩
      have htb_pos : 0 < Real.tanh b := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_pos (Real.sinh_pos_iff.mpr hb0) (Real.cosh_pos _)
      have hinv_gt : 1 < (Real.tanh b)⁻¹ := (one_lt_inv₀ htb_pos).mpr (Real.tanh_lt_one b)
      have ha_gt : Real.sinh h < (Real.tanh b)⁻¹ * Real.sinh h := by
        nlinarith [Real.sinh_pos_iff.mpr hh0]
      rw [hα_def, sinh_sq_coneSliceRadius_hyperbolic hb0 hh0 ht0.le hth,
        sinh_sq_div_sq_sub_sinh_sq_eq_inv ha_gt ht_oo]
      congr 1; ring
  have htri_base := slice_base_triangle_hyperbolic hm ha0
  have htri_slice := slice_base_triangle_hyperbolic hm hγ0
  rw [hapo] at htri_slice
  have hiso_h := isometry_coneLeafEmbed .hyperbolic 2 h
  have hiso_t := isometry_coneLeafEmbed .hyperbolic 2 t
  have hC_base_ne : sinX .hyperbolic (dist (ModelSpace.basePoint .hyperbolic 2)
      (polarPoint .hyperbolic (by decide) b 0)) ≠ 0 := by
    rw [sinX_hyperbolic, dist_basePoint_polarPoint_hyperbolic hb0.le 0]
    exact (Real.sinh_pos_iff.mpr hb0).ne'
  have hB_base_ne : sinX .hyperbolic (dist (ModelSpace.basePoint .hyperbolic 2)
      (regularPolygonVertex .hyperbolic (by decide) n a ⟨0, by omega⟩)) ≠ 0 := by
    rw [sinX_hyperbolic, htri_base.2.2.2.1]
    exact (Real.sinh_pos_iff.mpr (hypCircumradius_props hm ha0).1).ne'
  have hC'_base_ne : sinX .hyperbolic (dist (ModelSpace.basePoint .hyperbolic 2)
      (polarPoint .hyperbolic (by decide) α 0)) ≠ 0 := by
    rw [sinX_hyperbolic, dist_basePoint_polarPoint_hyperbolic hα0.le 0]
    exact (Real.sinh_pos_iff.mpr hα0).ne'
  have hB'_base_ne : sinX .hyperbolic (dist (ModelSpace.basePoint .hyperbolic 2)
      (regularPolygonVertex .hyperbolic (by decide) n γ ⟨0, by omega⟩)) ≠ 0 := by
    rw [sinX_hyperbolic, htri_slice.2.2.2.1]
    exact (Real.sinh_pos_iff.mpr (hypCircumradius_props hm hγ0).1).ne'
  refine ⟨hO_mem, hA_mem, hC_mem, hB_mem, hA'_mem, hC'_mem, hB'_mem,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hsh_sq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, htanh_γ,
    (by rw [show b = hypApothem n a from rfl, hcothb]; ring)⟩
  · rw [hC_eq]; exact hcone_tri.2.1
  · rw [hC'_eq, hα_def]; exact hcone_tri.1
  · rw [hC_eq]; exact hcone_tri.2.2.2.2.1
  · exact hcone_tri.2.2.2.2.2.1
  · rw [hC'_eq, hα_def]; exact hcone_tri.2.2.1
  · exact hcone_tri.2.2.2.1
  · rw [hC_eq]; exact hcone_tri.2.2.2.2.2.2.2.2.1
  · rw [hC'_eq, hα_def]; exact hcone_tri.2.2.2.2.2.2.2.1
  · exact hcone_tri.2.2.2.2.2.2.2.2.2.1
  · rw [hα_def]; exact hcone_tri.2.2.2.2.2.2.2.2.2.2
  · rw [← coneLeafEmbed_basePoint]
    exact (isRightAngleAt_coneLeafEmbed (by decide) 2 h _ _ _).mpr htri_base.1
  · rw [← coneLeafEmbed_basePoint, hiso_h.dist_eq]; exact htri_base.2.1
  · rw [hiso_h.dist_eq]; exact htri_base.2.2.1
  · rw [← coneLeafEmbed_basePoint, hiso_h.dist_eq]; exact htri_base.2.2.2.1
  · rw [← coneLeafEmbed_basePoint]
    exact (geodesicAngle_coneLeafEmbed (by decide) 2 h hB_base_ne hC_base_ne).trans
      htri_base.2.2.2.2.1
  · rw [← coneLeafEmbed_basePoint]
    exact (isRightAngleAt_coneLeafEmbed (by decide) 2 t _ _ _).mpr htri_slice.1
  · rw [← coneLeafEmbed_basePoint, hiso_t.dist_eq]; exact htri_slice.2.1
  · rw [hiso_t.dist_eq]; exact htri_slice.2.2.1
  · rw [← coneLeafEmbed_basePoint, hiso_t.dist_eq]; exact htri_slice.2.2.2.1
  · rw [← coneLeafEmbed_basePoint]
    exact (geodesicAngle_coneLeafEmbed (by decide) 2 t hB'_base_ne hC'_base_ne).trans
      htri_slice.2.2.2.2.1

end Papers.arxiv_2412_03080
