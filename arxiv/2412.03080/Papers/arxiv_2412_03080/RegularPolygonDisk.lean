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

public import Papers.arxiv_2412_03080.RegularPolygonGeom

import Mathlib.Analysis.Complex.Trigonometric

/-!
# Regular Polygonal Disks in Non-Euclidean Space Forms: Convexity, Symmetry, and Boundedness

Edge-length verification `dist_regularPolygonVertex_add_one`, half-space construction of the
regular $m$-gonal disk `regularPolygonDisk G hG m a`, vertex containment, measurability, geodesic
convexity `IsModelConvex`, dihedral invariance under `polyRotate` and `polyReflect`, open-hemisphere
confinement in $\mathbb{S}^2$, planar sector-angle decomposition `exists_sector_angle_coords`, and
boundedness in $\mathbb{H}^2$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_03080.dist_regularPolygonVertex_add_one`: consecutive vertex distance `a`.
* `Papers.arxiv_2412_03080.regularPolygonBaseNormal`, `regularPolygonEdgeNormal`,
  `ambientBilin_polarPoint_edgeNormal`, `regularPolygonDisk`,
  `mem_regularPolygonDisk_nonEuclidean_iff`, `measurableSet_regularPolygonDisk_nonEuclidean`,
  `isModelConvex_regularPolygonDisk`, `image_polyRotate_regularPolygonDisk`,
  `image_polyRotate_nat_regularPolygonDisk`, `image_polyReflect_regularPolygonDisk`,
  `regularPolygonVertex_mem_regularPolygonDisk`,
  `last_val_pos_of_mem_regularPolygonDisk_spherical`, `exists_sector_angle_coords`,
  `isBounded_regularPolygonDisk`: regular $m$-gonal disk $P_m(a)$ and its properties.

## Source correspondence

* `Mass_Center_and_Pappus.tex`, `arXiv:2412.03080v1`,
  Subsection 4.2.3 (`\label{right triangle2}`, lines 1471–1536).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2412_03080

open Bornology Set

/-! ### 1. Side-Length Verification of Consecutive Regular $m$-Gon Vertices -/

private lemma dist_regularPolygonVertex_add_one_eq_last {G : GeometryKind} (hG : G ≠ .euclidean)
    {m : ℕ} [NeZero m] (a : ℝ) (k : Fin m) :
    dist (regularPolygonVertex G hG m a k) (regularPolygonVertex G hG m a (k + 1)) =
      dist (regularPolygonVertex G hG m a ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one⟩)
        (regularPolygonVertex G hG m a 0) := by
  have hm : 0 < m := NeZero.pos m
  obtain ⟨kval, hk⟩ := k
  induction kval with
  | zero =>
      have h1 : (⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ : Fin m) + 1 = 0 := by
        ext; change (m - 1 + ((1 : Fin m) : ℕ)) % m = 0
        rw [Fin.coe_ofNat_eq_mod, Nat.add_mod_mod, Nat.sub_add_cancel hm, Nat.mod_self]
      have hrot := (polyRotate G (2 * Real.pi / m)).dist_eq
        (regularPolygonVertex G hG m a ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)
        (regularPolygonVertex G hG m a 0)
      rwa [polyRotate_regularPolygonVertex hG, polyRotate_regularPolygonVertex hG, h1] at hrot
  | succ t ih =>
      have hprev := ih (Nat.lt_of_succ_lt hk)
      have hrot := (polyRotate G (2 * Real.pi / m)).dist_eq
        (regularPolygonVertex G hG m a ⟨t, Nat.lt_of_succ_lt hk⟩)
        (regularPolygonVertex G hG m a (⟨t, Nat.lt_of_succ_lt hk⟩ + 1))
      rw [polyRotate_regularPolygonVertex hG, polyRotate_regularPolygonVertex hG] at hrot
      have ht_succ : (⟨t, Nat.lt_of_succ_lt hk⟩ : Fin m) + 1 = ⟨t + 1, hk⟩ := by
        ext; change (t + ((1 : Fin m) : ℕ)) % m = t + 1
        rw [Fin.coe_ofNat_eq_mod, Nat.add_mod_mod, Nat.mod_eq_of_lt hk]
      rw [ht_succ] at hprev hrot
      exact hrot.trans hprev

private lemma trig_polygon_edge_identity {sa ca sb cb sc cc sθ cθ δ : ℝ}
    (ha : ca ^ 2 + δ * sa ^ 2 = 1) (hb : cb ^ 2 + δ * sb ^ 2 = 1)
    (hc : cc ^ 2 + δ * sc ^ 2 = 1) (hθ : sθ ^ 2 + cθ ^ 2 = 1)
    (h1 : sa * cθ = ca * sθ * sb) (h2 : sb * cc = cb * cθ * sc)
    (hden : 1 - cb ^ 2 * sθ ^ 2 ≠ 0) :
    cc ^ 2 + δ * sc ^ 2 * (cθ ^ 2 - sθ ^ 2) = 1 - 2 * δ * sa ^ 2 := by
  have hca : ca ^ 2 = 1 - δ * sa ^ 2 := by linarith
  have hcc_eq : cc ^ 2 = 1 - δ * sc ^ 2 := by linarith
  have hcθ : cθ ^ 2 = 1 - sθ ^ 2 := by linarith
  have hdsb : δ * sb ^ 2 = 1 - cb ^ 2 := by linarith
  have hsc : sc ^ 2 = sb ^ 2 / (1 - cb ^ 2 * sθ ^ 2) := by
    rw [eq_div_iff hden]
    have h2sq : sb ^ 2 * cc ^ 2 = cb ^ 2 * cθ ^ 2 * sc ^ 2 := by
      linear_combination (sb * cc + cb * cθ * sc) * h2
    rw [hcc_eq, hcθ] at h2sq; linear_combination -h2sq - sc ^ 2 * hdsb
  have hcc : cc ^ 2 = cb ^ 2 * cθ ^ 2 / (1 - cb ^ 2 * sθ ^ 2) := by
    rw [eq_div_iff hden, hcc_eq, hcθ]
    linear_combination -δ * ((eq_div_iff hden).mp hsc) - hdsb
  have hsa : sa ^ 2 = sθ ^ 2 * sb ^ 2 / (1 - cb ^ 2 * sθ ^ 2) := by
    rw [eq_div_iff hden]
    have h1sq : sa ^ 2 * cθ ^ 2 = ca ^ 2 * sθ ^ 2 * sb ^ 2 := by
      linear_combination (sa * cθ + ca * sθ * sb) * h1
    rw [hca, hcθ] at h1sq; linear_combination h1sq - sa ^ 2 * sθ ^ 2 * hdsb
  have hcb : cb ^ 2 = 1 - δ * sb ^ 2 := by linarith
  rw [hcc, hsc, hsa, hcθ]; field_simp [hden]; rw [hcb]; ring

/-- Consecutive vertices of the spherical regular $m$-gon have geodesic distance `a`. -/
theorem dist_regularPolygonVertex_add_one_spherical {m : ℕ} [NeZero m] (hm : 3 ≤ m) {a : ℝ}
    (ha0 : 0 < a) (ha : a < 2 * Real.pi / m) (k : Fin m) :
    dist (regularPolygonVertex .spherical (by decide) m a k)
      (regularPolygonVertex .spherical (by decide) m a (k + 1)) = a := by
  have hθ := pi_div_mem_Ioo hm
  have hhalf_lt : a / 2 < Real.pi / 2 := (sph_params_bounds hm ha0 ha).2.1.trans hθ.2
  rw [dist_regularPolygonVertex_add_one_eq_last (by decide) a k,
    regularPolygonVertex_last_eq_reflect (by decide), regularPolygonVertex_def,
    polyReflect_polarPoint (by decide)]
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, zero_add,
    regularPolygonCircumradius_spherical]
  obtain ⟨hb0, hb_lt, _, htri1, _⟩ := sphApothem_props hm ha0 ha
  obtain ⟨_, hc_lt, htanc⟩ := sphCircumradius_props hm ha0 ha
  set b := sphApothem m a; set c := sphCircumradius m a
  have hcos_b_pos : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo ⟨by linarith, hb_lt⟩
  have hcos_c_pos : 0 < Real.cos c := Real.cos_pos_of_mem_Ioo ⟨by linarith, hc_lt⟩
  have hcos_θ_pos : 0 < Real.cos (Real.pi / m) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, hθ.2], hθ.2⟩
  have hcos_a2_pos : 0 < Real.cos (a / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hhalf_lt⟩
  have hden_pos : 0 < 1 - Real.cos b ^ 2 * Real.sin (Real.pi / m) ^ 2 := by
    have h0 : 0 < Real.sin b ^ 2 + Real.cos b ^ 2 * Real.cos (Real.pi / m) ^ 2 := by positivity
    linear_combination h0 + Real.sin_sq_add_cos_sq b +
      Real.cos b ^ 2 * Real.cos_sq_add_sin_sq (Real.pi / m)
  have h1 : Real.sin (a / 2) * Real.cos (Real.pi / m) =
      Real.cos (a / 2) * Real.sin (Real.pi / m) * Real.sin b := by
    simp only [Real.tan_eq_sin_div_cos] at htri1
    field_simp [hcos_a2_pos.ne', hcos_θ_pos.ne'] at htri1; exact htri1
  have h2 : Real.sin b * Real.cos c = Real.cos b * Real.cos (Real.pi / m) * Real.sin c := by
    simp only [Real.tan_eq_sin_div_cos] at htanc
    field_simp [hcos_b_pos.ne', hcos_c_pos.ne'] at htanc; linarith
  have hid := trig_polygon_edge_identity (δ := 1)
    (by simp) (by simp) (by simp) (Real.sin_sq_add_cos_sq (Real.pi / m)) h1 h2 hden_pos.ne'
  have hcos_a : Real.cos a = 1 - 2 * Real.sin (a / 2) ^ 2 := by
    have h := Real.cos_two_mul' (a / 2); rw [show 2 * (a / 2) = a by ring] at h
    linarith [Real.sin_sq_add_cos_sq (a / 2)]
  have hbilin : ambientBilin .spherical 2
      (polarPoint .spherical (by decide) c (-(Real.pi / m))).val
      (polarPoint .spherical (by decide) c (Real.pi / m)).val = Real.cos a := by
    rw [ambientBilin_polarPoint_2 (by decide)]
    simp only [sinX_spherical, cosX_spherical, deltaSign_spherical, one_mul, Real.sin_neg,
      Real.cos_neg]
    linarith [hid, hcos_a]
  rw [ModelSpace.dist_spherical_eq, hbilin, Real.arccos_cos ha0.le (by linarith)]

/-- Consecutive vertices of the hyperbolic regular $m$-gon have geodesic distance `a`. -/
theorem dist_regularPolygonVertex_add_one_hyperbolic {m : ℕ} [NeZero m] (hm : 3 ≤ m) {a : ℝ}
    (ha : 0 < a) (k : Fin m) :
    dist (regularPolygonVertex .hyperbolic (by decide) m a k)
      (regularPolygonVertex .hyperbolic (by decide) m a (k + 1)) = a := by
  have hθ := pi_div_mem_Ioo hm
  rw [dist_regularPolygonVertex_add_one_eq_last (by decide) a k,
    regularPolygonVertex_last_eq_reflect (by decide), regularPolygonVertex_def,
    polyReflect_polarPoint (by decide)]
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, zero_add,
    regularPolygonCircumradius_hyperbolic]
  obtain ⟨hb0, _, htri1, htanh_lt, _⟩ := hypApothem_props hm ha
  obtain ⟨_, htanhc⟩ := hypCircumradius_props hm ha
  set b := hypApothem m a; set c := hypCircumradius m a
  have hcos_θ_pos : 0 < Real.cos (Real.pi / m) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, hθ.2], hθ.2⟩
  have hden_pos : 0 < 1 - Real.cosh b ^ 2 * Real.sin (Real.pi / m) ^ 2 := by
    have ht : Real.tanh b ^ 2 < Real.cos (Real.pi / m) ^ 2 := by
      have ht0 : 0 ≤ Real.tanh b := Real.tanh_nonneg hb0.le; nlinarith
    rw [Real.tanh_eq_sinh_div_cosh, div_pow, div_lt_iff₀ (sq_pos_of_pos (Real.cosh_pos b))] at ht
    linear_combination Real.cosh b ^ 2 * Real.cos_sq_add_sin_sq (Real.pi / m) +
      Real.cosh_sq_sub_sinh_sq b + ht
  have h1 : Real.sinh (a / 2) * Real.cos (Real.pi / m) =
      Real.cosh (a / 2) * Real.sin (Real.pi / m) * Real.sinh b := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tan_eq_sin_div_cos] at htri1
    field_simp [(Real.cosh_pos (a / 2)).ne', hcos_θ_pos.ne'] at htri1; exact htri1
  have h2 : Real.sinh b * Real.cosh c = Real.cosh b * Real.cos (Real.pi / m) * Real.sinh c := by
    simp only [Real.tanh_eq_sinh_div_cosh] at htanhc
    field_simp [(Real.cosh_pos b).ne', (Real.cosh_pos c).ne'] at htanhc; linarith
  have hid := trig_polygon_edge_identity (δ := -1)
    (by linear_combination Real.cosh_sq_sub_sinh_sq (a / 2))
    (by linear_combination Real.cosh_sq_sub_sinh_sq b)
    (by linear_combination Real.cosh_sq_sub_sinh_sq c)
    (Real.sin_sq_add_cos_sq (Real.pi / m)) h1 h2 hden_pos.ne'
  have hcosh_a : Real.cosh a = 1 + 2 * Real.sinh (a / 2) ^ 2 := by
    have h := Real.cosh_two_mul (a / 2); rw [show 2 * (a / 2) = a by ring] at h
    linarith [Real.cosh_sq_sub_sinh_sq (a / 2)]
  have hbilin : -ambientBilin .hyperbolic 2
      (polarPoint .hyperbolic (by decide) c (-(Real.pi / m))).val
      (polarPoint .hyperbolic (by decide) c (Real.pi / m)).val = Real.cosh a := by
    rw [ambientBilin_polarPoint_2 (by decide)]
    simp only [sinX_hyperbolic, cosX_hyperbolic, deltaSign_hyperbolic, Real.sin_neg, Real.cos_neg]
    linarith [hid, hcosh_a]
  rw [ModelSpace.dist_hyperbolic_eq, hbilin, Real.arcosh_cosh ha.le]

/-- Consecutive vertices of the regular $m$-gon in non-Euclidean geometry have distance `a`. -/
theorem dist_regularPolygonVertex_add_one {G : GeometryKind} (hG : G ≠ .euclidean) {m : ℕ}
    [NeZero m] (hm : 3 ≤ m) {a : ℝ} (ha0 : 0 < a)
    (hGa : G = .spherical ∧ a < 2 * Real.pi / m ∨ G = .hyperbolic) (k : Fin m) :
    dist (regularPolygonVertex G hG m a k) (regularPolygonVertex G hG m a (k + 1)) = a := by
  rcases hGa with ⟨rfl, ha⟩ | rfl
  · exact dist_regularPolygonVertex_add_one_spherical hm ha0 ha k
  · exact dist_regularPolygonVertex_add_one_hyperbolic hm ha0 k

/-! ### 2. Edge Normals, Half-Space Disk Definition, Convexity, and Dihedral Symmetry -/

/-- Inward edge-normal vector in `Ambient 2` for edge `k = 0`:
$\mathbf{n}_0 = (0, -\cos_X b, \delta_X \sin_X b)$. -/
def regularPolygonBaseNormal (G : GeometryKind) (m : ℕ) (a : ℝ) : Ambient 2 :=
  let b := regularPolygonApothem G m a
  WithLp.toLp 2 ![0, -cosX G b, deltaSign G * sinX G b]

theorem regularPolygonBaseNormal_def (G : GeometryKind) (m : ℕ) (a : ℝ) :
    regularPolygonBaseNormal G m a =
      WithLp.toLp 2 ![0, -cosX G (regularPolygonApothem G m a),
        deltaSign G * sinX G (regularPolygonApothem G m a)] := by rfl

/-- Inward edge-normal vector in `Ambient 2` for edge `k : Fin m`. -/
def regularPolygonEdgeNormal (G : GeometryKind) (m : ℕ) (a : ℝ) (k : Fin m) : Ambient 2 :=
  rotAmbient (2 * Real.pi * (k : ℝ) / m) (regularPolygonBaseNormal G m a)

theorem regularPolygonEdgeNormal_def (G : GeometryKind) (m : ℕ) (a : ℝ) (k : Fin m) :
    regularPolygonEdgeNormal G m a k =
      rotAmbient (2 * Real.pi * (k : ℝ) / m) (regularPolygonBaseNormal G m a) := by rfl

theorem regularPolygonEdgeNormal_apply (G : GeometryKind) (m : ℕ) (a : ℝ) (k : Fin m) :
    (regularPolygonEdgeNormal G m a k) 0 =
      -cosX G (regularPolygonApothem G m a) * Real.sin (2 * Real.pi * (k : ℝ) / m) ∧
    (regularPolygonEdgeNormal G m a k) 1 =
      -cosX G (regularPolygonApothem G m a) * Real.cos (2 * Real.pi * (k : ℝ) / m) ∧
    (regularPolygonEdgeNormal G m a k) 2 =
      deltaSign G * sinX G (regularPolygonApothem G m a) := by
  rw [regularPolygonEdgeNormal_def]
  obtain ⟨h0, h1, h2⟩ := rotAmbient_apply (2 * Real.pi * (k : ℝ) / m)
    (regularPolygonBaseNormal G m a)
  simp only [regularPolygonBaseNormal_def, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 ⊢
  exact ⟨by linarith, by linarith, h2⟩

/-- Explicit bilinear pairing `ambientBilin G 2 x (regularPolygonEdgeNormal G m a k)`. -/
theorem ambientBilin_edgeNormal (G : GeometryKind) (m : ℕ) (a : ℝ) (x : Ambient 2) (k : Fin m) :
    ambientBilin G 2 x (regularPolygonEdgeNormal G m a k) =
      sinX G (regularPolygonApothem G m a) * x 2 -
        cosX G (regularPolygonApothem G m a) *
          (x 0 * Real.sin (2 * Real.pi * (k : ℝ) / m) +
            x 1 * Real.cos (2 * Real.pi * (k : ℝ) / m)) := by
  obtain ⟨hn0, hn1, hn2⟩ := regularPolygonEdgeNormal_apply G m a k
  rw [ambientBilin_two_apply, hn0, hn1, hn2]
  linear_combination (sinX G (regularPolygonApothem G m a) * x 2) * deltaSign_sq G

/-- Polar form of `ambientBilin G 2 (polarPoint G hG r φ).val (regularPolygonEdgeNormal G m a k)`
for `G ≠ .euclidean`. -/
theorem ambientBilin_polarPoint_edgeNormal {G : GeometryKind} (hG : G ≠ .euclidean) (m : ℕ)
    (a r φ : ℝ) (k : Fin m) :
    ambientBilin G 2 (polarPoint G hG r φ).val (regularPolygonEdgeNormal G m a k) =
      cosX G r * sinX G (regularPolygonApothem G m a) -
        sinX G r * cosX G (regularPolygonApothem G m a) *
          Real.cos (φ - 2 * Real.pi * (k : ℝ) / m) := by
  obtain ⟨hp0, hp1, hp2⟩ := polarPoint_coords hG r φ
  rw [ambientBilin_edgeNormal, hp0, hp1, hp2, Real.cos_sub]; ring

/-- The regular $m$-gonal disk $P_m(a) \subset \mathbb{X}^2$ centered at `(0, 0, 1)` with side
length $a$, defined for non-Euclidean geometries ($G \neq \mathrm{.euclidean}$) as the intersection
of the $m$ closed edge half-spaces; proved geodesically convex (`IsModelConvex`), bounded,
dihedral-symmetric, containing its vertices, and equal (in `RegularPolygonSector`) to the union of
its $2m$ right-triangular sectors. -/
def regularPolygonDisk (G : GeometryKind) (_hG : G ≠ .euclidean) (m : ℕ) (a : ℝ) :
    Set (ModelSpace G 2) :=
  ⋂ k : Fin m, {x | 0 ≤ ambientBilin G 2 x.val (regularPolygonEdgeNormal G m a k)}

theorem regularPolygonDisk_def (G : GeometryKind) (hG : G ≠ .euclidean) (m : ℕ) (a : ℝ) :
    regularPolygonDisk G hG m a =
      ⋂ k : Fin m, {x | 0 ≤ ambientBilin G 2 x.val (regularPolygonEdgeNormal G m a k)} := by
  rfl

theorem mem_regularPolygonDisk_nonEuclidean_iff {G : GeometryKind} (hG : G ≠ .euclidean)
    (m : ℕ) (a : ℝ) (x : ModelSpace G 2) :
    x ∈ regularPolygonDisk G hG m a ↔
      ∀ k : Fin m, 0 ≤ ambientBilin G 2 x.val (regularPolygonEdgeNormal G m a k) := by
  rw [regularPolygonDisk_def G hG m a, mem_iInter]; rfl

theorem isClosed_regularPolygonDisk_nonEuclidean {G : GeometryKind} (hG : G ≠ .euclidean)
    (m : ℕ) (a : ℝ) : IsClosed (regularPolygonDisk G hG m a) := by
  rw [regularPolygonDisk_def G hG m a]
  have hc : ∀ i : Fin 3, Continuous fun x : ModelSpace G 2 ↦ x.val i := fun i ↦
    (PiLp.continuous_apply 2 _ i).comp ModelSpace.continuous_val
  refine isClosed_iInter fun k ↦ isClosed_le continuous_const ?_
  simp_rw [ambientBilin_two_apply]
  exact (((hc 0).mul continuous_const).add ((hc 1).mul continuous_const)).add
    (continuous_const.mul ((hc 2).mul continuous_const))

theorem measurableSet_regularPolygonDisk_nonEuclidean {G : GeometryKind} (hG : G ≠ .euclidean)
    (m : ℕ) (a : ℝ) : MeasurableSet (regularPolygonDisk G hG m a) :=
  (isClosed_regularPolygonDisk_nonEuclidean hG m a).measurableSet

theorem isModelConvex_regularPolygonDisk {G : GeometryKind} (hG : G ≠ .euclidean) {m : ℕ}
    (_hm : 3 ≤ m) {a : ℝ} (_ha0 : 0 < a)
    (_hGa : G = .spherical ∧ a < 2 * Real.pi / m ∨ G = .hyperbolic) :
    IsModelConvex (regularPolygonDisk G hG m a) := by
  rw [regularPolygonDisk_def]
  refine isModelConvex_iInter fun k ↦ isModelConvex_iff.mpr fun p hp q hq r hr ↦ ?_
  rcases mem_geodesicSegment.mp hr with ⟨u, v, hu, hv, hrv⟩
  change 0 ≤ ambientBilin G 2 p.val _ at hp
  change 0 ≤ ambientBilin G 2 q.val _ at hq
  change 0 ≤ ambientBilin G 2 r.val _
  rw [hrv, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  positivity

private lemma polyRotate_regularPolygonEdgeNormal_bilin {G : GeometryKind} {m : ℕ} [NeZero m]
    (a : ℝ) (x : ModelSpace G 2) (k : Fin m) :
    ambientBilin G 2 (polyRotate G (2 * Real.pi / m) x).val
        (regularPolygonEdgeNormal G m a (k + 1)) =
      ambientBilin G 2 x.val (regularPolygonEdgeNormal G m a k) := by
  have hm : 0 < m := NeZero.pos m
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmod : ((k + 1 : Fin m) : ℕ) = (k.1 + 1) % m := by
    rw [Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.add_mod_mod]
  rw [val_polyRotate, regularPolygonEdgeNormal_def, regularPolygonEdgeNormal_def]
  have hrot_eq : rotAmbient (2 * Real.pi * ((k + 1 : Fin m) : ℝ) / m)
      (regularPolygonBaseNormal G m a) =
      rotAmbient (2 * Real.pi / m)
        (rotAmbient (2 * Real.pi * (k : ℝ) / m) (regularPolygonBaseNormal G m a)) := by
    rw [rotAmbient_add]
    by_cases hlt : k.1 + 1 < m
    · rw [hmod, Nat.mod_eq_of_lt hlt]; congr 1; push_cast; ring
    · have hk_eq : k.1 + 1 = m := by omega
      have hk_r : (k : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hk_eq
      rw [hmod, hk_eq, Nat.mod_self, Nat.cast_zero, mul_zero, zero_div, rotAmbient_zero]
      rw [show 2 * Real.pi * (k : ℝ) / m + 2 * Real.pi / m = 2 * Real.pi by
        rw [show 2 * Real.pi * (k : ℝ) / m + 2 * Real.pi / m =
          2 * Real.pi * (((k : ℝ) + 1) / m) by ring, hk_r, div_self hm_ne, mul_one],
        rotAmbient_two_pi]
  rw [hrot_eq, ambientBilin_rotAmbient]

private lemma polyRotate_mem_regularPolygonDisk_iff {G : GeometryKind} (hG : G ≠ .euclidean)
    {m : ℕ} (hm : 0 < m) (a : ℝ) (x : ModelSpace G 2) :
    polyRotate G (2 * Real.pi / m) x ∈ regularPolygonDisk G hG m a ↔
      x ∈ regularPolygonDisk G hG m a := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [mem_regularPolygonDisk_nonEuclidean_iff hG, mem_regularPolygonDisk_nonEuclidean_iff hG]
  exact ⟨fun h k ↦ by have := h (k + 1); rwa [polyRotate_regularPolygonEdgeNormal_bilin] at this,
    fun h k ↦ by have := h (k - 1); rwa [← sub_add_cancel k 1,
      polyRotate_regularPolygonEdgeNormal_bilin]⟩

private lemma polyReflect_mem_regularPolygonDisk_iff {G : GeometryKind} (hG : G ≠ .euclidean)
    {m : ℕ} (hm : 0 < m) (a : ℝ) (x : ModelSpace G 2) :
    polyReflect G x ∈ regularPolygonDisk G hG m a ↔ x ∈ regularPolygonDisk G hG m a := by
  have : NeZero m := ⟨hm.ne'⟩
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hrot_refl : ∀ θ : ℝ, reflAmbient (rotAmbient θ (regularPolygonBaseNormal G m a)) =
      rotAmbient (-θ) (regularPolygonBaseNormal G m a) := fun θ ↦ by
    have hr := reflAmbient_apply (rotAmbient θ (regularPolygonBaseNormal G m a))
    have ha := rotAmbient_apply θ (regularPolygonBaseNormal G m a)
    have hb := rotAmbient_apply (-θ) (regularPolygonBaseNormal G m a)
    have hbase : (regularPolygonBaseNormal G m a) 0 = 0 ∧
        (regularPolygonBaseNormal G m a) 1 = -cosX G (regularPolygonApothem G m a) ∧
        (regularPolygonBaseNormal G m a) 2 =
          deltaSign G * sinX G (regularPolygonApothem G m a) := by
      simp [regularPolygonBaseNormal_def]
    ext i; fin_cases i
    · change reflAmbient _ 0 = rotAmbient (-θ) _ 0
      rw [hr.1, ha.1, hb.1, hbase.1, hbase.2.1, Real.sin_neg]; ring
    · change reflAmbient _ 1 = rotAmbient (-θ) _ 1
      rw [hr.2.1, ha.2.1, hb.2.1, hbase.1, hbase.2.1, Real.sin_neg, Real.cos_neg]; ring
    · change reflAmbient _ 2 = rotAmbient (-θ) _ 2; rw [hr.2.2, ha.2.2, hb.2.2]
  have hrefl_bilin : ∀ k : Fin m,
      ambientBilin G 2 (polyReflect G x).val (regularPolygonEdgeNormal G m a k) =
        ambientBilin G 2 x.val (regularPolygonEdgeNormal G m a (-k)) := fun k ↦ by
    rw [val_polyReflect, regularPolygonEdgeNormal_def, regularPolygonEdgeNormal_def,
      ← ambientBilin_reflAmbient G, reflAmbient_reflAmbient, hrot_refl]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have h0 : (k.1 + (-k).1) % m = 0 := by
        have := congrArg Fin.val (add_neg_cancel k); rwa [Fin.val_add, Fin.val_zero] at this
      have hk_sum : k.1 + (-k).1 = m := by
        rcases Nat.dvd_of_mod_eq_zero h0 with ⟨q, hq⟩
        have hpos : 0 < k.1 := Fin.pos_iff_ne_zero.mpr hk0
        rcases q with _ | _ | q
        · simp at hq; omega
        · omega
        · exfalso; nlinarith [k.isLt, (-k).isLt]
      have hcast : ((-k : Fin m) : ℝ) = (m : ℝ) - k.1 := by
        rw [show ((-k : Fin m) : ℕ) = m - k.1 by omega, Nat.cast_sub k.isLt.le]
      rw [show 2 * Real.pi * ((-k : Fin m) : ℝ) / m =
          -(2 * Real.pi * (k.1 : ℝ) / m) + 2 * Real.pi by rw [hcast]; field_simp [hm_ne]; ring,
        ← rotAmbient_add, rotAmbient_two_pi]
  rw [mem_regularPolygonDisk_nonEuclidean_iff hG, mem_regularPolygonDisk_nonEuclidean_iff hG]
  exact ⟨fun h k ↦ by have hk := h (-k); rwa [hrefl_bilin, neg_neg] at hk,
    fun h k ↦ by rw [hrefl_bilin]; exact h (-k)⟩

/-- Invariance of `regularPolygonDisk` under rotation by `2 * π / m`. -/
theorem image_polyRotate_regularPolygonDisk {G : GeometryKind} (hG : G ≠ .euclidean)
    {m : ℕ} (hm : 0 < m) (a : ℝ) :
    polyRotate G (2 * Real.pi / m) '' regularPolygonDisk G hG m a =
      regularPolygonDisk G hG m a := by
  ext x; simp only [mem_image]
  refine ⟨by rintro ⟨y, hy, rfl⟩; exact (polyRotate_mem_regularPolygonDisk_iff hG hm a y).mpr hy,
    fun hx ↦ ⟨(polyRotate G (2 * Real.pi / m)).symm x,
      (polyRotate_mem_regularPolygonDisk_iff hG hm a _).mp
        (by simpa only [IsometryEquiv.apply_symm_apply] using hx),
      (polyRotate G (2 * Real.pi / m)).apply_symm_apply x⟩⟩

/-- Invariance of `regularPolygonDisk` under rotation by `2 * π * k / m` for `k : ℕ`. -/
theorem image_polyRotate_nat_regularPolygonDisk {G : GeometryKind} (hG : G ≠ .euclidean)
    {m : ℕ} (hm : 0 < m) (a : ℝ) (k : ℕ) :
    polyRotate G (2 * Real.pi * (k : ℝ) / m) '' regularPolygonDisk G hG m a =
      regularPolygonDisk G hG m a := by
  induction k with
  | zero =>
      ext x; simp only [Nat.cast_zero, mul_zero, zero_div, mem_image]
      exact ⟨by rintro ⟨y, hy, rfl⟩; rwa [show polyRotate G 0 y = y from
                    ModelSpace.ext (by rw [val_polyRotate, rotAmbient_zero])],
        fun hx ↦ ⟨x, hx, ModelSpace.ext (by rw [val_polyRotate, rotAmbient_zero])⟩⟩
  | succ t ih =>
      have heq : 2 * Real.pi * ((t + 1 : ℕ) : ℝ) / m =
          2 * Real.pi * (t : ℝ) / m + 2 * Real.pi / m := by push_cast; ring
      have hcomp : polyRotate G (2 * Real.pi * ((t + 1 : ℕ) : ℝ) / m) ''
          regularPolygonDisk G hG m a = polyRotate G (2 * Real.pi / m) ''
            (polyRotate G (2 * Real.pi * (t : ℝ) / m) '' regularPolygonDisk G hG m a) := by
        ext x; simp only [mem_image]
        exact ⟨by rintro ⟨y, hy, rfl⟩; exact ⟨_, ⟨y, hy, rfl⟩, by rw [polyRotate_add, ← heq]⟩,
          by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, by rw [polyRotate_add, ← heq]⟩⟩
      rw [hcomp, ih, image_polyRotate_regularPolygonDisk hG hm a]

/-- Invariance of `regularPolygonDisk` under reflection `polyReflect G`. -/
theorem image_polyReflect_regularPolygonDisk {G : GeometryKind} (hG : G ≠ .euclidean)
    {m : ℕ} (hm : 0 < m) (a : ℝ) :
    polyReflect G '' regularPolygonDisk G hG m a = regularPolygonDisk G hG m a := by
  ext x; simp only [mem_image]
  refine ⟨by rintro ⟨y, hy, rfl⟩; exact (polyReflect_mem_regularPolygonDisk_iff hG hm a y).mpr hy,
    fun hx ↦ ⟨polyReflect G x, (polyReflect_mem_regularPolygonDisk_iff hG hm a x).mpr hx,
      ModelSpace.ext (by rw [val_polyReflect, val_polyReflect, reflAmbient_reflAmbient])⟩⟩

private lemma cos_pi_div_sub_le {m : ℕ} (hm : 3 ≤ m) (j : Fin m) :
    Real.cos (Real.pi / m - 2 * Real.pi * (j : ℝ) / m) ≤ Real.cos (Real.pi / m) := by
  have hm_pos : 0 < m := by omega
  have hθ := pi_div_mem_Ioo hm
  by_cases hj0 : j.1 = 0
  · rw [hj0, Nat.cast_zero, mul_zero, zero_div, sub_zero]
  · have hj1 : (1 : ℝ) ≤ j.1 := by exact_mod_cast Nat.pos_of_ne_zero hj0
    have hjm : (j.1 : ℝ) ≤ (m : ℝ) - 1 := by
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      rw [← hcast]; exact_mod_cast (by omega : j.1 ≤ m - 1)
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
    set ψ := 2 * Real.pi * (j : ℝ) / m - Real.pi / m
    have hcos_eq : Real.cos (Real.pi / m - 2 * Real.pi * (j : ℝ) / m) = Real.cos ψ := by
      rw [← Real.cos_neg]; congr 1; dsimp only [ψ]; ring
    have hψ_lo : Real.pi / m ≤ ψ := by
      have hle : 2 * Real.pi * (1 : ℝ) / m ≤ 2 * Real.pi * (j : ℝ) / m :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hj1 (by positivity)) (by positivity)
      dsimp only [ψ]; linarith [show Real.pi / m = 2 * Real.pi * 1 / m - Real.pi / m by ring]
    have hψ_hi : ψ ≤ 2 * Real.pi - Real.pi / m := by
      have h2m : 2 * Real.pi * (j : ℝ) / m ≤ 2 * Real.pi - 2 * (Real.pi / m) := by
        rw [show 2 * Real.pi - 2 * (Real.pi / m) = 2 * Real.pi * ((m : ℝ) - 1) / m by
          field_simp [hm_ne]]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hjm (by positivity))
          (by positivity)
      dsimp only [ψ]; linarith [hθ.1]
    rw [hcos_eq]
    rcases le_or_gt ψ Real.pi with hle | hgt
    · exact Real.antitoneOn_cos ⟨hθ.1.le, by linarith [hθ.2]⟩ ⟨le_trans hθ.1.le hψ_lo, hle⟩ hψ_lo
    · rw [show Real.cos ψ = Real.cos (2 * Real.pi - ψ) by
        rw [show 2 * Real.pi - ψ = (-ψ) + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_neg]]
      exact Real.antitoneOn_cos ⟨hθ.1.le, by linarith [hθ.2]⟩
        ⟨by linarith [hψ_hi, hθ.1], by linarith [hgt]⟩ (by linarith [hψ_hi])

private lemma polyRotate_regularPolygonVertex_zero {G : GeometryKind} (hG : G ≠ .euclidean)
    {m : ℕ} (a : ℝ) (k : Fin m) :
    regularPolygonVertex G hG m a k =
      polyRotate G (2 * Real.pi * (k : ℝ) / m)
        (polarPoint G hG (regularPolygonCircumradius G m a) (Real.pi / m)) := by
  rw [regularPolygonVertex_def, polyRotate_polarPoint hG]; ring_nf

/-- Every vertex `regularPolygonVertex G hG m a k` lies in `regularPolygonDisk G hG m a`. -/
theorem regularPolygonVertex_mem_regularPolygonDisk {G : GeometryKind} (hG : G ≠ .euclidean)
    {m : ℕ} (hm : 3 ≤ m) {a : ℝ} (ha0 : 0 < a)
    (hGa : G = .spherical ∧ a < 2 * Real.pi / m ∨ G = .hyperbolic) (k : Fin m) :
    regularPolygonVertex G hG m a k ∈ regularPolygonDisk G hG m a := by
  have hm_pos : 0 < m := by omega
  rcases hGa with ⟨rfl, ha⟩ | rfl
  · rw [polyRotate_regularPolygonVertex_zero (by decide),
      ← image_polyRotate_nat_regularPolygonDisk (by decide) hm_pos a k.1]
    refine mem_image_of_mem _ ((mem_regularPolygonDisk_nonEuclidean_iff (by decide) m a _).mpr
      fun j ↦ ?_)
    rw [ambientBilin_polarPoint_edgeNormal (by decide)]
    simp only [regularPolygonCircumradius_spherical, regularPolygonApothem_spherical,
      sinX_spherical, cosX_spherical]
    obtain ⟨hb0, hb_lt, _, _, _⟩ := sphApothem_props hm ha0 ha
    obtain ⟨hc0, hc_lt, htanc⟩ := sphCircumradius_props hm ha0 ha
    have hcb := Real.cos_pos_of_mem_Ioo ⟨by linarith, hb_lt⟩
    have hcc := Real.cos_pos_of_mem_Ioo ⟨by linarith, hc_lt⟩
    have hmul := mul_le_mul_of_nonneg_left (cos_pi_div_sub_le hm j)
      (mul_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hc0.le, by linarith⟩) hcb.le)
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos] at htanc
    have hdiv := (div_eq_div_iff hcb.ne' hcc.ne').mp (by simpa [mul_div_assoc'] using htanc)
    linarith
  · rw [polyRotate_regularPolygonVertex_zero (by decide),
      ← image_polyRotate_nat_regularPolygonDisk (by decide) hm_pos a k.1]
    refine mem_image_of_mem _ ((mem_regularPolygonDisk_nonEuclidean_iff (by decide) m a _).mpr
      fun j ↦ ?_)
    rw [ambientBilin_polarPoint_edgeNormal (by decide)]
    simp only [regularPolygonCircumradius_hyperbolic, regularPolygonApothem_hyperbolic,
      sinX_hyperbolic, cosX_hyperbolic]
    obtain ⟨hb0, _, _, _, _⟩ := hypApothem_props hm ha0
    obtain ⟨hc0, htanhc⟩ := hypCircumradius_props hm ha0
    have hcb := Real.cosh_pos (hypApothem m a); have hcc := Real.cosh_pos (hypCircumradius m a)
    have hmul := mul_le_mul_of_nonneg_left (cos_pi_div_sub_le hm j)
      (mul_nonneg (Real.sinh_nonneg_iff.mpr hc0.le) hcb.le)
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh] at htanhc
    have hdiv := (div_eq_div_iff hcb.ne' hcc.ne').mp (by simpa [mul_div_assoc'] using htanhc)
    linarith

/-! ### 3. Roots-of-Unity Sum, Hemisphere Confinement, and Boundedness -/

private lemma sum_cos_sin_roots_of_unity {m : ℕ} (hm : 2 ≤ m) :
    (∑ k : Fin m, Real.cos (2 * Real.pi * (k : ℝ) / m)) = 0 ∧
      (∑ k : Fin m, Real.sin (2 * Real.pi * (k : ℝ) / m)) = 0 := by
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hω_ne : ω ≠ 1 := by
    intro h1; rw [Complex.exp_eq_one_iff] at h1; rcases h1 with ⟨n, hn⟩
    rw [show (2 * ↑Real.pi * Complex.I / ↑m : ℂ) = ((2 * Real.pi / m : ℝ) : ℂ) * Complex.I by
      push_cast; ring, show (n : ℂ) * (2 * ↑Real.pi * Complex.I) =
      ((n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring] at hn
    have him := congrArg Complex.im hn
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero] at him
    have heq : (1 : ℝ) = (n : ℝ) * m := by
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      field_simp [hm_ne, h2pi] at him ⊢; linarith
    have hn1 : (1 : ℝ) ≤ n := by
      exact_mod_cast Int.cast_pos.mp ((mul_pos_iff_of_pos_right
        (by exact_mod_cast (by omega : 0 < m) : (0 : ℝ) < m)).mp (by linarith))
    nlinarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]
  have hgeom : (∑ k : Fin m, ω ^ (k : ℕ)) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ω ^ k), geom_sum_eq hω_ne]
    have hωm : ω ^ m = 1 := by
      dsimp only [ω]; rw [← Complex.exp_nat_mul]
      have hm_c : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      rw [show (m : ℂ) * (2 * ↑Real.pi * Complex.I / ↑m) =
          ((1 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I) by push_cast; field_simp [hm_c],
        Complex.exp_nat_mul_two_pi_mul_I]
    rw [hωm, sub_self, zero_div]
  have hterm : ∀ k : Fin m,
      ω ^ (k : ℕ) = ((Real.cos (2 * Real.pi * (k : ℝ) / m) : ℝ) : ℂ) +
        ((Real.sin (2 * Real.pi * (k : ℝ) / m) : ℝ) : ℂ) * Complex.I := fun k ↦ by
    dsimp only [ω]; rw [← Complex.exp_nat_mul]
    rw [show ((k : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / ↑m) =
        ((2 * Real.pi * (k : ℝ) / m : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I]
  have hre : (∑ k : Fin m, Real.cos (2 * Real.pi * (k : ℝ) / m)) =
      (∑ k : Fin m, ω ^ (k : ℕ)).re := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [hterm k, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
  have him : (∑ k : Fin m, Real.sin (2 * Real.pi * (k : ℝ) / m)) =
      (∑ k : Fin m, ω ^ (k : ℕ)).im := by
    rw [Complex.im_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [hterm k, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im]; ring
  exact ⟨by rw [hre, hgeom, Complex.zero_re], by rw [him, hgeom, Complex.zero_im]⟩

/-- Every point in `regularPolygonDisk .spherical (by decide) m a` (`3 ≤ m`, `0 < a < 2 * π / m`)
has strictly positive last coordinate `0 < x.val 2` (so lies in the open upper hemisphere). -/
theorem last_val_pos_of_mem_regularPolygonDisk_spherical {m : ℕ} (hm : 3 ≤ m) {a : ℝ}
    (ha0 : 0 < a) (ha : a < 2 * Real.pi / m) {x : ModelSpace .spherical 2}
    (hx : x ∈ regularPolygonDisk .spherical (by decide) m a) : 0 < x.val 2 := by
  have hx_mem := (mem_regularPolygonDisk_nonEuclidean_iff (by decide) m a x).mp hx
  obtain ⟨hb0, hb_lt, _, _, _⟩ := sphApothem_props hm ha0 ha
  set b := sphApothem m a
  have hsinb_pos : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb0 (by linarith)
  have hcosb_pos : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo ⟨by linarith, hb_lt⟩
  have hroots := sum_cos_sin_roots_of_unity (by omega : 2 ≤ m)
  have hterm : ∀ k : Fin m, ambientBilin .spherical 2 x.val
      (regularPolygonEdgeNormal .spherical m a k) =
      Real.sin b * x.val 2 - Real.cos b * (x.val 0 * Real.sin (2 * Real.pi * (k : ℝ) / m) +
        x.val 1 * Real.cos (2 * Real.pi * (k : ℝ) / m)) := fun k ↦ by
    dsimp only [b]; rw [ambientBilin_edgeNormal]
    simp only [regularPolygonApothem_spherical, sinX_spherical, cosX_spherical]
  have hsum_normal : ∑ k : Fin m, ambientBilin .spherical 2 x.val
      (regularPolygonEdgeNormal .spherical m a k) = (m : ℝ) * Real.sin b * x.val 2 := by
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hroots.1, hroots.2]
    ring
  have hnonneg : 0 ≤ (m : ℝ) * Real.sin b * x.val 2 :=
    hsum_normal ▸ Finset.sum_nonneg fun k _ ↦ hx_mem k
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  refine lt_of_le_of_ne (nonneg_of_mul_nonneg_right hnonneg (mul_pos hm_pos hsinb_pos))
    fun hx2_0 ↦ ?_
  have hnorm_sp : x.val 0 ^ 2 + x.val 1 ^ 2 = 1 := by
    have hp := x.ambientBilin_val_self_spherical
    rw [ambientBilin_two_apply, deltaSign_spherical, ← hx2_0] at hp; linarith
  have hk_eq0 : ∀ k : Fin m, x.val 0 * Real.sin (2 * Real.pi * (k : ℝ) / m) +
      x.val 1 * Real.cos (2 * Real.pi * (k : ℝ) / m) = 0 := fun k ↦ by
    have hk := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hx_mem j).mp
      (by rw [hsum_normal, ← hx2_0, mul_zero]) k (Finset.mem_univ k)
    rw [hterm, ← hx2_0, mul_zero, zero_sub, neg_eq_zero] at hk
    exact (mul_eq_zero.mp hk).resolve_left hcosb_pos.ne'
  have hx1 : x.val 1 = 0 := by simpa using hk_eq0 ⟨0, by omega⟩
  have hx0_1 : x.val 0 * Real.sin (2 * Real.pi / m) = 0 := by
    simpa [hx1] using hk_eq0 ⟨1, by omega⟩
  have h2pi_lt : 0 < 2 * Real.pi / m ∧ 2 * Real.pi / m < Real.pi := by
    have h2m : (2 : ℝ) < m := by exact_mod_cast (by omega : 2 < m)
    exact ⟨div_pos (by positivity) hm_pos, by rw [div_lt_iff₀ hm_pos]; nlinarith [Real.pi_pos]⟩
  have hx0 : x.val 0 = 0 :=
    (mul_eq_zero.mp hx0_1).resolve_right (Real.sin_pos_of_pos_of_lt_pi h2pi_lt.1 h2pi_lt.2).ne'
  rw [hx0, hx1] at hnorm_sp; norm_num at hnorm_sp

/-- Sector-angle decomposition for any planar vector `(u₀, u₁)`: there exist `k : Fin m` and
`δφ ∈ [-π / m, π / m]` such that `u₀ = √(u₀² + u₁²) sin(2πk/m + δφ)` and
`u₁ = √(u₀² + u₁²) cos(2πk/m + δφ)`. -/
theorem exists_sector_angle_coords {m : ℕ} (hm : 0 < m) (u₀ u₁ : ℝ) :
    ∃ (k : Fin m) (δφ : ℝ), δφ ∈ Icc (-(Real.pi / m)) (Real.pi / m) ∧
      u₀ = Real.sqrt (u₀ ^ 2 + u₁ ^ 2) * Real.sin (2 * Real.pi * (k : ℝ) / m + δφ) ∧
      u₁ = Real.sqrt (u₀ ^ 2 + u₁ ^ 2) * Real.cos (2 * Real.pi * (k : ℝ) / m + δφ) := by
  by_cases h0 : u₀ ^ 2 + u₁ ^ 2 = 0
  · have hu₀ : u₀ = 0 := by nlinarith
    have hu₁ : u₁ = 0 := by nlinarith
    have hpim : 0 ≤ Real.pi / m := div_nonneg Real.pi_pos.le (Nat.cast_nonneg m)
    refine ⟨⟨0, hm⟩, 0, ⟨neg_nonpos.mpr hpim, hpim⟩, ?_, ?_⟩ <;> simp [hu₀, hu₁]
  · set rsp := Real.sqrt (u₀ ^ 2 + u₁ ^ 2)
    have hrsp_pos : 0 < rsp := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm h0))
    set z : ℂ := (u₁ : ℂ) + (u₀ : ℂ) * Complex.I
    have hz_norm : ‖z‖ = rsp := by
      dsimp only [z, rsp]; rw [Complex.norm_add_mul_I, add_comm (u₁ ^ 2)]
    have hz_ne : z ≠ 0 := fun h ↦ hrsp_pos.ne' (by rw [← hz_norm, h, norm_zero])
    set φ := Complex.arg z
    have hcosφ : Real.cos φ = u₁ / rsp := by
      rw [← hz_norm]; simpa [φ, z] using Complex.cos_arg hz_ne
    have hsinφ : Real.sin φ = u₀ / rsp := by
      rw [← hz_norm]; simpa [φ, z] using Complex.sin_arg z
    set t : ℝ := φ * m / (2 * Real.pi); set j : ℤ := ⌊t + 1 / 2⌋
    have hj_diff : |t - j| ≤ 1 / 2 := by
      have h1 : (j : ℝ) ≤ t + 1 / 2 := Int.floor_le (t + 1 / 2)
      have h2 : t + 1 / 2 < (j : ℝ) + 1 := Int.lt_floor_add_one (t + 1 / 2)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hm_pos_z : (0 : ℤ) < m := by exact_mod_cast hm
    set k0 : ℕ := (j % m).toNat
    have hk0_int : (k0 : ℤ) = j % m := Int.toNat_of_nonneg (Int.emod_nonneg j hm_pos_z.ne')
    let k : Fin m := ⟨k0, by rw [← Int.ofNat_lt, hk0_int]; exact Int.emod_lt_of_pos j hm_pos_z⟩
    obtain ⟨q, hq⟩ : ∃ q : ℤ, j = k0 + m * q :=
      ⟨j / m, by have h := Int.mul_ediv_add_emod j m; linarith⟩
    set δφ : ℝ := (φ - 2 * Real.pi * (k : ℝ) / m) - 2 * Real.pi * q
    have hδφ_Icc : δφ ∈ Icc (-(Real.pi / m)) (Real.pi / m) := by
      have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      have hj_r : (j : ℝ) = (k0 : ℝ) + (m : ℝ) * (q : ℝ) := by exact_mod_cast hq
      have hφ_eq : φ = t * (2 * Real.pi / m) := by dsimp only [t]; field_simp [Real.pi_ne_zero]
      have hrew : δφ = (t - j) * (2 * Real.pi / m) := by
        dsimp only [δφ]; rw [hφ_eq, hj_r]; field_simp [hm_ne]; ring
      rw [hrew, show 2 * Real.pi / m = 2 * (Real.pi / m) by ring]
      have hbd := abs_le.mp hj_diff
      have hpim_nn : 0 ≤ Real.pi / m := div_nonneg Real.pi_pos.le (Nat.cast_nonneg m)
      exact ⟨by nlinarith, by nlinarith⟩
    have hang : 2 * Real.pi * (k : ℝ) / m + δφ = φ - q * (2 * Real.pi) := by
      dsimp only [δφ]; ring
    refine ⟨k, δφ, hδφ_Icc, ?_, ?_⟩
    · rw [hang, Real.sin_sub_int_mul_two_pi, hsinφ]; field_simp [hrsp_pos.ne']
    · rw [hang, Real.cos_sub_int_mul_two_pi, hcosφ]; field_simp [hrsp_pos.ne']

private lemma hyperbolic_bound_step {c₁ s₁ x₂ rsp : ℝ} (hc_pos : 0 < c₁ - s₁)
    (hs_nn : 0 ≤ s₁) (hx2_pos : 0 < x₂) (hrsp_nn : 0 ≤ rsp) (hrsp_sq : rsp ^ 2 = x₂ ^ 2 - 1)
    (h1 : c₁ * rsp ≤ s₁ * x₂) : (c₁ - s₁) * x₂ ≤ c₁ := by
  have hc₁_pos : 0 < c₁ := by linarith
  have h1_sq : (c₁ * rsp) ^ 2 ≤ (s₁ * x₂) ^ 2 :=
    (sq_le_sq₀ (mul_nonneg hc₁_pos.le hrsp_nn) (mul_nonneg hs_nn hx2_pos.le)).mpr h1
  have hsq_diff : (c₁ ^ 2 - s₁ ^ 2) * x₂ ^ 2 ≤ c₁ ^ 2 := by rw [mul_pow, hrsp_sq] at h1_sq; linarith
  have hcs_sq : ((c₁ - s₁) * x₂) ^ 2 ≤ c₁ ^ 2 :=
    calc ((c₁ - s₁) * x₂) ^ 2 = (c₁ - s₁) ^ 2 * x₂ ^ 2 := by ring
      _ ≤ (c₁ ^ 2 - s₁ ^ 2) * x₂ ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      _ ≤ c₁ ^ 2 := hsq_diff
  exact (sq_le_sq₀ (mul_nonneg hc_pos.le hx2_pos.le) hc₁_pos.le).mp hcs_sq

/-- Boundedness of `regularPolygonDisk G hG m a` in non-Euclidean geometries. -/
theorem isBounded_regularPolygonDisk {G : GeometryKind} (hG : G ≠ .euclidean) {m : ℕ}
    (hm : 3 ≤ m) {a : ℝ} (ha : 0 < a) :
    IsBounded (regularPolygonDisk G hG m a) := by
  cases G
  · exact False.elim (hG rfl)
  · exact (isCompact_univ : IsCompact (univ : Set (ModelSpace .spherical 2))).isBounded.subset
      (subset_univ _)
  · rw [isBounded_iff_isBounded_image_val, isBounded_iff_forall_norm_le]
    obtain ⟨hb0, _, _, htanh_lt, _⟩ := hypApothem_props hm ha
    set b := hypApothem m a
    have hcoshb_pos : 0 < Real.cosh b := Real.cosh_pos b
    have hθ := pi_div_mem_Ioo hm
    have hc_pos : 0 < Real.cosh b * Real.cos (Real.pi / m) - Real.sinh b := by
      rw [Real.tanh_eq_sinh_div_cosh, div_lt_iff₀ hcoshb_pos] at htanh_lt; linarith
    set B : ℝ := (Real.cosh b * Real.cos (Real.pi / m) - Real.sinh b)⁻¹ * Real.cosh b + 1
    refine ⟨Real.sqrt (2 * B ^ 2), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx_mem := (mem_regularPolygonDisk_nonEuclidean_iff (by decide) m a x).mp hx
    have hx_sp_sq : x.val 0 ^ 2 + x.val 1 ^ 2 = x.val 2 ^ 2 - 1 := by
      have hp := x.ambientBilin_val_self_hyperbolic
      rw [ambientBilin_two_apply, deltaSign_hyperbolic] at hp; linarith
    have hx2_pos : 0 < x.val 2 := x.last_val_pos_hyperbolic
    set rsp := Real.sqrt (x.val 0 ^ 2 + x.val 1 ^ 2)
    obtain ⟨k, δφ, hδφ, hx0_eq, hx1_eq⟩ :=
      exists_sector_angle_coords (by omega : 0 < m) (x.val 0) (x.val 1)
    have hcos_ge : Real.cos (Real.pi / m) ≤ Real.cos δφ := by
      rw [← Real.cos_abs δφ]
      exact Real.antitoneOn_cos
        ⟨abs_nonneg _, le_trans (abs_le.mpr hδφ) (by linarith [hθ.2, Real.pi_pos])⟩
        ⟨hθ.1.le, by linarith [hθ.2, Real.pi_pos]⟩ (abs_le.mpr hδφ)
    have hproj : x.val 0 * Real.sin (2 * Real.pi * (k : ℝ) / m) +
        x.val 1 * Real.cos (2 * Real.pi * (k : ℝ) / m) = rsp * Real.cos δφ := by
      have hx0' : x.val 0 = rsp * Real.sin (2 * Real.pi * (k : ℝ) / m + δφ) := hx0_eq
      have hx1' : x.val 1 = rsp * Real.cos (2 * Real.pi * (k : ℝ) / m + δφ) := hx1_eq
      rw [hx0', hx1']
      conv_rhs =>
        rw [show δφ = (2 * Real.pi * (k : ℝ) / m + δφ) - 2 * Real.pi * (k : ℝ) / m by ring,
          Real.cos_sub]
      ring
    have hk_ge : Real.cos (Real.pi / m) * rsp ≤
        x.val 0 * Real.sin (2 * Real.pi * (k : ℝ) / m) +
          x.val 1 * Real.cos (2 * Real.pi * (k : ℝ) / m) := by
      rw [hproj, mul_comm]; exact mul_le_mul_of_nonneg_left hcos_ge (Real.sqrt_nonneg _)
    have hk_bilin := hx_mem k
    rw [ambientBilin_edgeNormal] at hk_bilin
    simp only [regularPolygonApothem_hyperbolic, sinX_hyperbolic, cosX_hyperbolic] at hk_bilin
    have h1 : Real.cosh b * Real.cos (Real.pi / m) * rsp ≤ Real.sinh b * x.val 2 := by
      have h' := mul_le_mul_of_nonneg_left hk_ge hcoshb_pos.le; linarith
    have h3' : (Real.cosh b * Real.cos (Real.pi / m) - Real.sinh b) * x.val 2 ≤ Real.cosh b :=
      (hyperbolic_bound_step hc_pos (Real.sinh_nonneg_iff.mpr hb0.le) hx2_pos (Real.sqrt_nonneg _)
        (by rw [Real.sq_sqrt (by positivity), hx_sp_sq]) h1).trans
        (mul_le_of_le_one_right hcoshb_pos.le (Real.cos_le_one _))
    have hx2_le : x.val 2 ≤ B := by
      have hle := mul_le_mul_of_nonneg_left h3' (inv_nonneg.mpr hc_pos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at hle
      dsimp only [B]; linarith
    have hsq : ‖x.val‖ ^ 2 ≤ 2 * B ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [hx2_pos]
    exact Real.le_sqrt_of_sq_le hsq

end Papers.arxiv_2412_03080
